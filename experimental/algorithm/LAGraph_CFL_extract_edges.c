//------------------------------------------------------------------------------
// LAGraph_CFL_extract_edges_multi.c: Parallelized advanced extraction of terminal
// edges involved in at least one Context-Free Language (CFL) derivation for
// selected pair sets.
//
// Key Optimizations:
//  - Flat per-thread reusable TLS worklists ({A, i, j}) with zero inter-level frees.
//  - Two-stage merge: adaptive serial/parallel Counting Sort by symbol A followed
//    by dual-mode LSD Radix Sort by (src_node, dst_node).
//  - Work-proportional OpenMP thread scaling via GRAIN thresholds.
//  - Zero-TLS serial fast path for small BFS levels (direct write to next.q).
//  - Lock-free atomic bitwise claim operations (cfl_bit_test_and_set_atomic).
//  - De-multiplexed Frontier by non-terminal symbol A (CFL_Frontier).
//  - 16-byte state items {i, j} with 64-bit GrB_Index.
//  - 11-bit LSD Radix Sort with bitwise mask-based pass skipping (OR ^ AND).
//  - Hybrid fallback to qsort for small frontiers (n < 512).
//  - Merging F = {j_1 < j_2 < ... < j_m} with rows of matrices B, C and adj[a]
//    using cfl_gallop_search.
//  - Zero-copy HyperCSR unpack without GrB_Matrix_dup, qsort, or dense row
//    offsets.
//  - Usage of PathsView (bucket index), CFL_RowPresence, and visited bitsets.
//------------------------------------------------------------------------------

#include "LG_internal.h"
#include <LAGraphX.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(_OPENMP)
#include <omp.h>
#else
static inline int omp_get_max_threads(void) {
    return 1;
}
static inline int omp_get_thread_num(void) {
    return 0;
}
#endif

#ifndef MIN
#define MIN(a, b) (((a) < (b)) ? (a) : (b))
#endif

// Memory budget divisor for bucket index allocation.
#define BUCKET_MEM_BUDGET_DIVISOR 4

// Minimum number of non-empty rows required before allocating a bucket index.
#define MIN_VECS_FOR_BUCKETS 32

// Maximum range size threshold for switching from binary search to linear scan.
#define BINARY_SEARCH_THRESHOLD 8

// Radix sort parameters for vertex pair queue sorting.
#define RADIX_BITS 11
#define RADIX_SIZE (1u << RADIX_BITS)
#define SORT_SMALL 512

// Threshold for switching to intra-symbol parallel radix sort.
#define BIG_SYMBOL_THRESHOLD (1u << 20)

// Minimum work volume (vertex pairs) per OpenMP thread.
#define CFL_PARALLEL_GRAIN (1u << 13)

// --- Grammar & Rule Indices ---

// Binary rule A -> B C
typedef struct {
    int32_t A; // Left-hand side symbol
    int32_t B; // First symbol on the right-hand side
    int32_t C; // Second symbol on the right-hand side
} CFL_Triple;

// Terminal rule A -> a
typedef struct {
    int32_t A; // Left-hand side symbol
    int32_t a; // Right-hand terminal symbol
} CFL_TermRule;

// Right-hand side pair (B, C) of a binary rule stored inside BinaryIndex.
typedef struct {
    int32_t B;
    int32_t C;
} BinRule;

// CSR-style lookup index mapping nonterminal A to its sorted, deduplicated
// binary rules A -> B C.
typedef struct {
    BinRule *rules; // Flat array of binary rules grouped by LHS symbol A
    size_t *offset; // Row offsets [symbols_amount + 1] into `rules`
} BinaryIndex;

// Wrapper for a single terminal symbol stored inside TermIndex.
typedef struct {
    int32_t a;
} TermRule;

// CSR-style lookup index mapping nonterminal A to its sorted, deduplicated
// terminal rules A -> a.
typedef struct {
    TermRule *rules; // Flat array of terminal rules grouped by LHS symbol A
    size_t *offset;  // Row offsets [symbols_amount + 1] into `rules`
} TermIndex;

// --- Graph Views & Bitsets ---

// Zero-copy view wrapper around GraphBLAS HyperCSR matrices for fast indexed access.
typedef struct {
    GrB_Matrix mat;
    GrB_Index *Ap;
    GrB_Index *Ah;
    GrB_Index *Aj;
    void *Ax;
    GrB_Index Ap_size;
    GrB_Index Ah_size;
    GrB_Index Aj_size;
    GrB_Index Ax_size;
    GrB_Index nvec;
    GrB_Index nnz;
    bool iso;
    bool open;
    uint64_t *visited;
    GrB_Index *bstart;
    uint32_t shift;
    GrB_Index nbuckets;
} PathsView;

// Dense bit-matrix tracking which nonterminal reachability matrices contain
// at least one entry in a given row.
typedef struct {
    size_t words;   // Number of 64-bit words per row: ceil(symbols_amount / 64)
    uint64_t *bits; // Bit array [n * words] indexed by [row * words + word]
} CFL_RowPresence;

// --- BFS Frontier & Parallel Worklists ---

// Represents a pair of vertex indices (i, j) in graph traversal
typedef struct {
    GrB_Index src_node;
    GrB_Index dst_node;
} CFL_VertexPair;

// Flat TLS entry storing target nonterminal A alongside vertex pair (i, j)
typedef struct {
    int32_t A;
    GrB_Index src_node;
    GrB_Index dst_node;
} CFL_FlatPair;

// Dynamic queue for vertex pairs associated with a specific nonterminal symbol
typedef struct {
    CFL_VertexPair *v; // Contiguous buffer of vertex pairs
    size_t n;          // Current number of pairs in the queue
    size_t cap;        // Allocated capacity of `v` in elements
} CFL_PairQueue;

// De-multiplexed BFS frontier holding pair queues for all nonterminals
typedef struct {
    CFL_PairQueue *q;    // Array of pair queues [symbols_amount]
    int32_t *active;     // Nonterminals with non-empty queues at current BFS level
    size_t active_count; // Number of active nonterminals
} CFL_Frontier;

// Flat reusable thread-local storage (TLS) buffer
typedef struct {
    CFL_FlatPair *v; // Contiguous buffer of flat pairs {A, i, j}
    size_t n;        // Current number of buffered pairs
    size_t cap;      // Allocated capacity of `v` in elements
} ThreadLocalWorklist;

// Work unit representing a contiguous group of pairs sharing (A, i)
typedef struct {
    int32_t A;
    GrB_Index i;
    size_t start_offset;
    size_t count;
} CFL_Task;

// --- Low-Level Bitwise & Search Helpers ---

static inline size_t cfl_grow_capacity(size_t current_cap, size_t min_needed) {
    if (current_cap == 0) {
        return min_needed > 256 ? min_needed : 256;
    }
    size_t new_cap = current_cap + (current_cap >> 1); // Grow by factor of 1.5
    if (new_cap < min_needed) {
        new_cap = min_needed;
    }
    return new_cap;
}

// Non-atomic test-and-set on the 'visited' bitset (for single-threaded execution).
static inline bool cfl_bit_test_and_set_serial(uint64_t *visited, GrB_Index p) {
    uint64_t m = UINT64_C(1) << (p & 63);
    bool old = (visited[p >> 6] & m) != 0;
    visited[p >> 6] |= m;
    return old;
}

// Thread-safe atomic test-and-set on the 'visited' bitset using test-and-test-and-set.
static inline bool cfl_bit_test_and_set_atomic(uint64_t *visited, GrB_Index p) {
    uint64_t m = UINT64_C(1) << (p & 63);
    if (__atomic_load_n(&visited[p >> 6], __ATOMIC_RELAXED) & m) {
        return true;
    }
    return (__atomic_fetch_or(&visited[p >> 6], m, __ATOMIC_RELAXED) & m) != 0;
}

// Exponential search (galloping search) helper to locate elements in sorted arrays.
static inline GrB_Index cfl_gallop_search(const GrB_Index *arr, GrB_Index pos,
                                          GrB_Index len, GrB_Index target_val) {
    if (pos >= len || arr[pos] >= target_val) {
        return pos;
    }
    GrB_Index step = 1;
    while (pos + step < len && arr[pos + step] < target_val) {
        pos += step;
        step <<= 1;
    }
    GrB_Index low = pos;
    GrB_Index high = (pos + step < len) ? (pos + step) : len;
    while (low < high) {
        GrB_Index mid = low + (high - low) / 2;
        if (arr[mid] < target_val) {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    return low;
}

static inline bool cfl_gallop_next_match(const GrB_Index *a, size_t a_len, size_t *a_idx,
                                         const GrB_Index *b, GrB_Index b_end,
                                         GrB_Index *b_idx) {
    size_t i = *a_idx;
    GrB_Index j = *b_idx;
    while (i < a_len && j < b_end) {
        if (a[i] < b[j]) {
            i = cfl_gallop_search(a, i, a_len, b[j]);
        } else if (b[j] < a[i]) {
            j = cfl_gallop_search(b, j, b_end, a[i]);
        } else {
            *a_idx = i;
            *b_idx = j;
            return true;
        }
    }
    *a_idx = i;
    *b_idx = j;
    return false;
}

// --- Queue, TLS & Frontier Operations ---

static inline GrB_Info cfl_pair_queue_reserve(CFL_PairQueue *q, size_t min_needed) {
    if (min_needed <= q->cap) {
        return GrB_SUCCESS;
    }
    size_t nc = cfl_grow_capacity(q->cap, min_needed);
    if (nc < q->cap || nc > SIZE_MAX / sizeof(CFL_VertexPair)) {
        return GrB_OUT_OF_MEMORY;
    }
    GrB_Info info =
        LAGraph_Realloc((void **)&q->v, nc, q->cap, sizeof(CFL_VertexPair), NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }
    q->cap = nc;
    return GrB_SUCCESS;
}

static inline GrB_Info cfl_pair_queue_push(CFL_PairQueue *q, CFL_VertexPair pair) {
    GrB_Info info = cfl_pair_queue_reserve(q, q->n + 1);
    if (info != GrB_SUCCESS) {
        return info;
    }
    q->v[q->n++] = pair;
    return GrB_SUCCESS;
}

static inline GrB_Info cfl_flat_tls_push(ThreadLocalWorklist *tls_buf, int32_t A,
                                         GrB_Index i, GrB_Index j) {
    if (tls_buf->n == tls_buf->cap) {
        size_t nc = cfl_grow_capacity(tls_buf->cap, tls_buf->n + 1);
        if (nc < tls_buf->cap || nc > SIZE_MAX / sizeof(CFL_FlatPair)) {
            return GrB_OUT_OF_MEMORY;
        }
        GrB_Info info = LAGraph_Realloc((void **)&tls_buf->v, nc, tls_buf->cap,
                                        sizeof(CFL_FlatPair), NULL);
        if (info != GrB_SUCCESS) {
            return info;
        }
        tls_buf->cap = nc;
    }
    tls_buf->v[tls_buf->n++] = (CFL_FlatPair){A, i, j};
    return GrB_SUCCESS;
}

static int cfl_compare_vertex_pairs(const void *a, const void *b) {
    const CFL_VertexPair *x = (const CFL_VertexPair *)a;
    const CFL_VertexPair *y = (const CFL_VertexPair *)b;
    if (x->src_node != y->src_node) {
        return x->src_node < y->src_node ? -1 : 1;
    }
    return (x->dst_node > y->dst_node) - (x->dst_node < y->dst_node);
}

// Hybrid LSD radix and quicksort routine for pair queues.
static GrB_Info cfl_sort_pair_queue(CFL_PairQueue *q, CFL_PairQueue *tmp) {
    size_t n = q->n;
    if (n <= 1) {
        return GrB_SUCCESS;
    }
    if (n < SORT_SMALL) {
        qsort(q->v, n, sizeof(CFL_VertexPair), cfl_compare_vertex_pairs);
        return GrB_SUCCESS;
    }

    GrB_Index or_src = 0, and_src = ~(GrB_Index)0;
    GrB_Index or_dst = 0, and_dst = ~(GrB_Index)0;
    for (size_t k = 0; k < n; k++) {
        or_src |= q->v[k].src_node;
        and_src &= q->v[k].src_node;
        or_dst |= q->v[k].dst_node;
        and_dst &= q->v[k].dst_node;
    }

    GrB_Index diff[2] = {or_dst ^ and_dst,
                         or_src ^ and_src}; // 0 = dst_node, 1 = src_node
    if (diff[0] == 0 && diff[1] == 0) {
        return GrB_SUCCESS;
    }

    if (tmp->cap < n) {
        GrB_Info info =
            LAGraph_Realloc((void **)&tmp->v, n, tmp->cap, sizeof(CFL_VertexPair), NULL);
        if (info != GrB_SUCCESS) {
            return info;
        }
        tmp->cap = n;
    }

    CFL_VertexPair *src = q->v;
    CFL_VertexPair *dst = tmp->v;

    for (int pass = 0; pass < 2; pass++) {
        const bool sortBySrc = (pass == 1);
        GrB_Index diff_bit = diff[pass];
        if (diff_bit == 0) {
            continue;
        }

        unsigned shifts[64 / RADIX_BITS + 1];
        size_t num_shifts = 0;
        for (unsigned sh = 0; sh < 64; sh += RADIX_BITS) {
            if (((diff_bit >> sh) & (RADIX_SIZE - 1)) != 0) {
                shifts[num_shifts++] = sh;
            }
        }
        if (num_shifts == 0) {
            continue;
        }

        size_t hist[num_shifts][RADIX_SIZE];
        memset(hist, 0, num_shifts * RADIX_SIZE * sizeof(size_t));

        for (size_t k = 0; k < n; k++) {
            GrB_Index val = sortBySrc ? src[k].src_node : src[k].dst_node;
            for (size_t s = 0; s < num_shifts; s++) {
                hist[s][(val >> shifts[s]) & (RADIX_SIZE - 1)]++;
            }
        }

        for (size_t s = 0; s < num_shifts; s++) {
            unsigned sh = shifts[s];
            size_t *cnt = hist[s];

            size_t sum = 0;
            for (unsigned b = 0; b < RADIX_SIZE; b++) {
                size_t c = cnt[b];
                cnt[b] = sum;
                sum += c;
            }

            for (size_t k = 0; k < n; k++) {
                GrB_Index val = sortBySrc ? src[k].src_node : src[k].dst_node;
                dst[cnt[(val >> sh) & (RADIX_SIZE - 1)]++] = src[k];
            }

            CFL_VertexPair *temp = src;
            src = dst;
            dst = temp;
        }
    }

    if (src != q->v) {
        CFL_VertexPair *tmp_p = q->v;
        size_t tmp_c = q->cap;

        q->v = tmp->v;
        q->cap = tmp->cap;

        tmp->v = tmp_p;
        tmp->cap = tmp_c;
    }
    return GrB_SUCCESS;
}

// Intra-symbol parallel LSD radix sort for large pair queues (>= BIG_SYMBOL_THRESHOLD).
static GrB_Info cfl_sort_pair_queue_parallel(CFL_PairQueue *q, CFL_PairQueue *tmp,
                                             int max_threads) {
    size_t n = q->n;
    int nth_sort = (int)MIN((size_t)max_threads, n / CFL_PARALLEL_GRAIN);
    if (nth_sort <= 1) {
        return cfl_sort_pair_queue(q, tmp);
    }

    GrB_Index or_src = 0, and_src = ~(GrB_Index)0;
    GrB_Index or_dst = 0, and_dst = ~(GrB_Index)0;

#pragma omp parallel for num_threads(nth_sort) reduction(| : or_src, or_dst)             \
    reduction(& : and_src, and_dst)
    for (size_t k = 0; k < n; k++) {
        or_src |= q->v[k].src_node;
        and_src &= q->v[k].src_node;
        or_dst |= q->v[k].dst_node;
        and_dst &= q->v[k].dst_node;
    }

    GrB_Index diff[2] = {or_dst ^ and_dst, or_src ^ and_src};
    if (diff[0] == 0 && diff[1] == 0) {
        return GrB_SUCCESS;
    }

    if (tmp->cap < n) {
        GrB_Info info =
            LAGraph_Realloc((void **)&tmp->v, n, tmp->cap, sizeof(CFL_VertexPair), NULL);
        if (info != GrB_SUCCESS) {
            return info;
        }
        tmp->cap = n;
    }

    size_t(*thread_hist)[RADIX_SIZE] = NULL;
    size_t(*thread_offset)[RADIX_SIZE] = NULL;
    GrB_Info info = LAGraph_Malloc((void **)&thread_hist, (size_t)nth_sort,
                                   sizeof(*thread_hist), NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }
    info = LAGraph_Malloc((void **)&thread_offset, (size_t)nth_sort,
                          sizeof(*thread_offset), NULL);
    if (info != GrB_SUCCESS) {
        LAGraph_Free((void **)&thread_hist, NULL);
        return info;
    }

    CFL_VertexPair *src = q->v;
    CFL_VertexPair *dst = tmp->v;

    for (int pass = 0; pass < 2; pass++) {
        const bool sortBySrc = (pass == 1);
        GrB_Index diff_bit = diff[pass];
        if (diff_bit == 0) {
            continue;
        }

        unsigned shifts[64 / RADIX_BITS + 1];
        size_t num_shifts = 0;
        for (unsigned sh = 0; sh < 64; sh += RADIX_BITS) {
            if (((diff_bit >> sh) & (RADIX_SIZE - 1)) != 0) {
                shifts[num_shifts++] = sh;
            }
        }
        if (num_shifts == 0) {
            continue;
        }

        for (size_t s = 0; s < num_shifts; s++) {
            unsigned sh = shifts[s];

#pragma omp parallel for num_threads(nth_sort)
            for (int t = 0; t < nth_sort; t++) {
                memset(thread_hist[t], 0, RADIX_SIZE * sizeof(size_t));
                size_t start = (size_t)t * n / (size_t)nth_sort;
                size_t end = (size_t)(t + 1) * n / (size_t)nth_sort;
                for (size_t k = start; k < end; k++) {
                    GrB_Index val = sortBySrc ? src[k].src_node : src[k].dst_node;
                    thread_hist[t][(val >> sh) & (RADIX_SIZE - 1)]++;
                }
            }

            size_t running_sum = 0;
            for (unsigned b = 0; b < RADIX_SIZE; b++) {
                for (int t = 0; t < nth_sort; t++) {
                    thread_offset[t][b] = running_sum;
                    running_sum += thread_hist[t][b];
                }
            }

#pragma omp parallel for num_threads(nth_sort)
            for (int t = 0; t < nth_sort; t++) {
                size_t start = (size_t)t * n / (size_t)nth_sort;
                size_t end = (size_t)(t + 1) * n / (size_t)nth_sort;
                size_t local_pos[RADIX_SIZE];
                memcpy(local_pos, thread_offset[t], RADIX_SIZE * sizeof(size_t));
                for (size_t k = start; k < end; k++) {
                    GrB_Index val = sortBySrc ? src[k].src_node : src[k].dst_node;
                    unsigned b_idx = (val >> sh) & (RADIX_SIZE - 1);
                    dst[local_pos[b_idx]++] = src[k];
                }
            }

            CFL_VertexPair *temp = src;
            src = dst;
            dst = temp;
        }
    }

    LAGraph_Free((void **)&thread_hist, NULL);
    LAGraph_Free((void **)&thread_offset, NULL);

    if (src != q->v) {
        CFL_VertexPair *tmp_p = q->v;
        size_t tmp_c = q->cap;

        q->v = tmp->v;
        q->cap = tmp->cap;

        tmp->v = tmp_p;
        tmp->cap = tmp_c;
    }

    return GrB_SUCCESS;
}

static GrB_Info cfl_frontier_init(CFL_Frontier *F, size_t symbols_amount) {
    memset(F, 0, sizeof(*F));
    GrB_Info info =
        LAGraph_Calloc((void **)&F->q, symbols_amount, sizeof(CFL_PairQueue), NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }
    info = LAGraph_Malloc((void **)&F->active, symbols_amount, sizeof(int32_t), NULL);
    if (info != GrB_SUCCESS) {
        LAGraph_Free((void **)&F->q, NULL);
        memset(F, 0, sizeof(*F));
        return info;
    }
    return GrB_SUCCESS;
}

static void cfl_frontier_free(CFL_Frontier *F, size_t symbols_amount) {
    if (!F) {
        return;
    }
    if (F->q) {
        for (size_t a = 0; a < symbols_amount; a++) {
            LAGraph_Free((void **)&F->q[a].v, NULL);
        }
        LAGraph_Free((void **)&F->q, NULL);
    }
    LAGraph_Free((void **)&F->active, NULL);
    memset(F, 0, sizeof(*F));
}

// Direct single-threaded addition of a pair to the next frontier queue without TLS.
static inline GrB_Info cfl_frontier_claim_pair_serial(const PathsView *fast_paths,
                                                      int32_t A, GrB_Index i, GrB_Index j,
                                                      GrB_Index pos, CFL_Frontier *F) {
    const PathsView *v = &fast_paths[A];
    if (!v->open || pos >= v->nnz || !v->visited) {
        return GrB_INVALID_INDEX;
    }
    if (cfl_bit_test_and_set_serial(v->visited, pos)) {
        return GrB_SUCCESS;
    }

    CFL_PairQueue *queue = &F->q[A];
    if (queue->n == 0) {
        F->active[F->active_count++] = A;
    }
    return cfl_pair_queue_push(queue, (CFL_VertexPair){i, j});
}

// Thread-safe addition of {A, i, j} into the thread's flat reusable TLS buffer.
static inline GrB_Info cfl_frontier_claim_pair_tls(const PathsView *fast_paths, int32_t A,
                                                   GrB_Index i, GrB_Index j,
                                                   GrB_Index pos,
                                                   ThreadLocalWorklist *my_tls) {
    const PathsView *v = &fast_paths[A];
    if (!v->open || pos >= v->nnz || !v->visited) {
        return GrB_INVALID_INDEX;
    }
    if (cfl_bit_test_and_set_atomic(v->visited, pos)) {
        return GrB_SUCCESS;
    }

    return cfl_flat_tls_push(my_tls, A, i, j);
}

// --- HyperCSR PathsView & CFL_RowPresence ---

static GrB_Info paths_view_close(PathsView *v) {
    if (!v || !v->open) {
        return GrB_SUCCESS;
    }
    GrB_Info info = GxB_Matrix_pack_HyperCSR(
        v->mat, &v->Ap, &v->Ah, &v->Aj, (void **)&v->Ax, v->Ap_size, v->Ah_size,
        v->Aj_size, v->Ax_size, v->iso, v->nvec, false, NULL);
    LAGraph_Free((void **)&v->visited, NULL);
    LAGraph_Free((void **)&v->bstart, NULL);
    memset(v, 0, sizeof(*v));
    return info;
}

// Builds a bucket index for rapid row lookup inside sparse matrices.
static GrB_Info paths_view_build_buckets(PathsView *v, GrB_Index n) {
    if (v->nvec < MIN_VECS_FOR_BUCKETS) {
        return GrB_SUCCESS;
    }

    GrB_Index base = (v->nvec * 2 + v->nnz) * sizeof(GrB_Index);
    GrB_Index max_nb = base / BUCKET_MEM_BUDGET_DIVISOR / sizeof(GrB_Index);
    if (max_nb < v->nvec) {
        max_nb = v->nvec;
    }

    uint32_t shift = 0;
    while (((n >> shift) + 1) > max_nb) {
        shift++;
    }

    GrB_Index nb = (n >> shift) + 1;
    GrB_Info info = LAGraph_Malloc((void **)&v->bstart, nb + 1, sizeof(GrB_Index), NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }

    v->shift = shift;
    v->nbuckets = nb;

    GrB_Index m = 0;
    for (GrB_Index b = 0; b <= nb; b++) {
        while (m < v->nvec && (v->Ah[m] >> shift) < b) {
            m++;
        }
        v->bstart[b] = m;
    }

    return GrB_SUCCESS;
}

static GrB_Info paths_view_open(PathsView *v, GrB_Matrix mat, GrB_Index n,
                                bool make_visited) {
    GrB_Info info = GrB_SUCCESS;
    memset(v, 0, sizeof(*v));
    if (!mat) {
        return GrB_SUCCESS;
    }

    v->mat = mat;
    info = GrB_Matrix_wait(mat, GrB_MATERIALIZE);
    if (info != GrB_SUCCESS) {
        return info;
    }

    info = GxB_Matrix_unpack_HyperCSR(mat, &v->Ap, &v->Ah, &v->Aj, (void **)&v->Ax,
                                      &v->Ap_size, &v->Ah_size, &v->Aj_size, &v->Ax_size,
                                      &v->iso, &v->nvec, NULL, NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }

    v->open = true;
    v->nnz = (v->Ap && v->nvec) ? v->Ap[v->nvec] : 0;

    if (make_visited && v->nnz > 0) {
        info = LAGraph_Calloc((void **)&v->visited, (v->nnz + 63) / 64, sizeof(uint64_t),
                              NULL);
        if (info != GrB_SUCCESS) {
            paths_view_close(v);
            return info;
        }
    }

    info = paths_view_build_buckets(v, n);
    if (info != GrB_SUCCESS) {
        paths_view_close(v);
        return info;
    }

    return GrB_SUCCESS;
}

static inline bool paths_view_find_row_range(const PathsView *v, GrB_Index row_idx,
                                             GrB_Index *out_start, GrB_Index *out_end) {
    if (!v->open || v->nvec == 0) {
        return false;
    }

    GrB_Index lo, hi;
    if (v->bstart) {
        GrB_Index b = row_idx >> v->shift;
        if (b >= v->nbuckets) {
            return false;
        }
        lo = v->bstart[b];
        hi = v->bstart[b + 1];
        if (lo == hi) {
            return false;
        }
        if (v->shift == 0) {
            goto have_row;
        }
    } else {
        lo = 0;
        hi = v->nvec;
    }

    while (hi - lo > BINARY_SEARCH_THRESHOLD) {
        GrB_Index m = lo + (hi - lo) / 2;
        if (v->Ah[m] < row_idx) {
            lo = m + 1;
        } else {
            hi = m;
        }
    }
    while (lo < hi && v->Ah[lo] < row_idx) {
        lo++;
    }

    if (lo >= v->nvec || v->Ah[lo] != row_idx) {
        return false;
    }

have_row:
    if (out_start) {
        *out_start = v->Ap[lo];
    }
    if (out_end) {
        *out_end = v->Ap[lo + 1];
    }
    return true;
}

static inline bool paths_view_find_col_in_range(const PathsView *v, GrB_Index start,
                                                GrB_Index end, GrB_Index col_idx,
                                                GrB_Index *out_idx) {
    GrB_Index e = end;
    while (end - start > BINARY_SEARCH_THRESHOLD) {
        GrB_Index m = start + (end - start) / 2;
        if (v->Aj[m] < col_idx) {
            start = m + 1;
        } else {
            end = m;
        }
    }
    while (start < end && v->Aj[start] < col_idx) {
        start++;
    }

    if (start < e && v->Aj[start] == col_idx) {
        if (out_idx) {
            *out_idx = start;
        }
        return true;
    }
    return false;
}

static inline bool paths_view_find_elem(const PathsView *v, GrB_Index row_idx,
                                        GrB_Index col_idx, GrB_Index *out_idx) {
    GrB_Index start, end;
    if (!paths_view_find_row_range(v, row_idx, &start, &end)) {
        return false;
    }
    return paths_view_find_col_in_range(v, start, end, col_idx, out_idx);
}

static GrB_Info init_row_presence(CFL_RowPresence *rp, const PathsView *fast_paths,
                                  size_t symbols_amount, GrB_Index n) {
    memset(rp, 0, sizeof(*rp));
    if (symbols_amount == 0 || n == 0) {
        return GrB_SUCCESS;
    }

    rp->words = (symbols_amount + 63) / 64;
    GrB_Info info =
        LAGraph_Calloc((void **)&rp->bits, n * rp->words, sizeof(uint64_t), NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }

    for (size_t a = 0; a < symbols_amount; a++) {
        const PathsView *v = &fast_paths[a];
        if (!v->open || v->nvec == 0) {
            continue;
        }

        size_t word_offset = a >> 6;
        uint64_t mask = UINT64_C(1) << (a & 63);

        for (GrB_Index h = 0; h < v->nvec; h++) {
            GrB_Index row = v->Ah[h];
            if (row < n) {
                rp->bits[row * rp->words + word_offset] |= mask;
            }
        }
    }

    return GrB_SUCCESS;
}

static inline bool row_presence_has(const CFL_RowPresence *rp, int32_t symbol,
                                    GrB_Index row) {
    if (!rp->bits) {
        return true;
    }
    size_t word_offset = (size_t)symbol >> 6;
    uint64_t mask = UINT64_C(1) << (symbol & 63);
    return (rp->bits[row * rp->words + word_offset] & mask) != 0;
}

static void free_row_presence(CFL_RowPresence *rp) {
    if (!rp) {
        return;
    }
    LAGraph_Free((void **)&rp->bits, NULL);
    memset(rp, 0, sizeof(*rp));
}

// --- Grammar Rule Indexing (Binary & Terminal) ---

static int cfl_compare_binary_rules(const void *pa, const void *pb) {
    const BinRule *a = pa;
    const BinRule *b = pb;
    if (a->B != b->B) {
        return a->B < b->B ? -1 : 1;
    }
    if (a->C != b->C) {
        return a->C < b->C ? -1 : 1;
    }
    return 0;
}

static GrB_Info build_binary_index(BinaryIndex *bi, const CFL_Triple *triples,
                                   size_t triples_count, size_t symbols_amount) {
    memset(bi, 0, sizeof(*bi));
    GrB_Info info =
        LAGraph_Calloc((void **)&bi->offset, symbols_amount + 1, sizeof(size_t), NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }

    for (size_t z = 0; z < triples_count; z++) {
        int32_t A = triples[z].A;
        if (A >= 0 && (size_t)A < symbols_amount) {
            bi->offset[(size_t)A + 1]++;
        }
    }

    for (size_t a = 0; a < symbols_amount; a++) {
        bi->offset[a + 1] += bi->offset[a];
    }

    size_t total = bi->offset[symbols_amount];
    info = LAGraph_Malloc((void **)&bi->rules, total ? total : 1, sizeof(BinRule), NULL);
    if (info != GrB_SUCCESS) {
        LAGraph_Free((void **)&bi->offset, NULL);
        return info;
    }

    size_t *cursor = NULL;
    info = LAGraph_Malloc((void **)&cursor, symbols_amount ? symbols_amount : 1,
                          sizeof(size_t), NULL);
    if (info != GrB_SUCCESS) {
        LAGraph_Free((void **)&bi->rules, NULL);
        LAGraph_Free((void **)&bi->offset, NULL);
        memset(bi, 0, sizeof(*bi));
        return info;
    }
    memcpy(cursor, bi->offset, symbols_amount * sizeof(size_t));

    for (size_t z = 0; z < triples_count; z++) {
        int32_t A = triples[z].A;
        if (A >= 0 && (size_t)A < symbols_amount) {
            bi->rules[cursor[A]++] = (BinRule){triples[z].B, triples[z].C};
        }
    }
    LAGraph_Free((void **)&cursor, NULL);

    size_t write_pos = 0;
    for (size_t a = 0; a < symbols_amount; a++) {
        size_t start = bi->offset[a];
        size_t count = bi->offset[a + 1] - start;
        bi->offset[a] = write_pos;

        if (count > 0) {
            qsort(&bi->rules[start], count, sizeof(BinRule), cfl_compare_binary_rules);

            bi->rules[write_pos++] = bi->rules[start];
            for (size_t i = 1; i < count; i++) {
                if (bi->rules[start + i].B != bi->rules[write_pos - 1].B ||
                    bi->rules[start + i].C != bi->rules[write_pos - 1].C) {
                    bi->rules[write_pos++] = bi->rules[start + i];
                }
            }
        }
    }
    bi->offset[symbols_amount] = write_pos;

    return GrB_SUCCESS;
}

static void free_binary_index(BinaryIndex *bi) {
    if (!bi) {
        return;
    }
    LAGraph_Free((void **)&bi->rules, NULL);
    LAGraph_Free((void **)&bi->offset, NULL);
    memset(bi, 0, sizeof(*bi));
}

static int compare_term_rules(const void *pa, const void *pb) {
    const TermRule *a = pa;
    const TermRule *b = pb;
    return (a->a > b->a) - (a->a < b->a);
}

static GrB_Info build_term_index(TermIndex *ti, const CFL_TermRule *terminal_rules,
                                 size_t terminal_count, size_t symbols_amount) {
    memset(ti, 0, sizeof(*ti));
    GrB_Info info =
        LAGraph_Calloc((void **)&ti->offset, symbols_amount + 1, sizeof(size_t), NULL);
    if (info != GrB_SUCCESS) {
        return info;
    }

    for (size_t z = 0; z < terminal_count; z++) {
        int32_t A = terminal_rules[z].A;
        if (A >= 0 && (size_t)A < symbols_amount) {
            ti->offset[(size_t)A + 1]++;
        }
    }

    for (size_t a = 0; a < symbols_amount; a++) {
        ti->offset[a + 1] += ti->offset[a];
    }

    size_t total = ti->offset[symbols_amount];
    info = LAGraph_Malloc((void **)&ti->rules, total ? total : 1, sizeof(TermRule), NULL);
    if (info != GrB_SUCCESS) {
        LAGraph_Free((void **)&ti->offset, NULL);
        return info;
    }

    size_t *cursor = NULL;
    info = LAGraph_Malloc((void **)&cursor, symbols_amount ? symbols_amount : 1,
                          sizeof(size_t), NULL);
    if (info != GrB_SUCCESS) {
        LAGraph_Free((void **)&ti->rules, NULL);
        LAGraph_Free((void **)&ti->offset, NULL);
        memset(ti, 0, sizeof(*ti));
        return info;
    }
    memcpy(cursor, ti->offset, symbols_amount * sizeof(size_t));

    for (size_t z = 0; z < terminal_count; z++) {
        int32_t A = terminal_rules[z].A;
        if (A >= 0 && (size_t)A < symbols_amount) {
            ti->rules[cursor[A]++] = (TermRule){terminal_rules[z].a};
        }
    }
    LAGraph_Free((void **)&cursor, NULL);

    size_t write_pos = 0;
    for (size_t a = 0; a < symbols_amount; a++) {
        size_t start = ti->offset[a];
        size_t count = ti->offset[a + 1] - start;
        ti->offset[a] = write_pos;

        if (count > 0) {
            qsort(&ti->rules[start], count, sizeof(TermRule), compare_term_rules);

            ti->rules[write_pos++] = ti->rules[start];
            for (size_t i = 1; i < count; i++) {
                if (ti->rules[start + i].a != ti->rules[write_pos - 1].a) {
                    ti->rules[write_pos++] = ti->rules[start + i];
                }
            }
        }
    }
    ti->offset[symbols_amount] = write_pos;

    return GrB_SUCCESS;
}

static void free_term_index(TermIndex *ti) {
    if (!ti) {
        return;
    }
    LAGraph_Free((void **)&ti->rules, NULL);
    LAGraph_Free((void **)&ti->offset, NULL);
    memset(ti, 0, sizeof(*ti));
}

// --- Output Matrix Assembly ---

static GrB_Info cfl_build_edge_matrix_from_view(GrB_Matrix *out, GrB_Index n,
                                                const PathsView *v) {
    if (!v->open || !v->visited || v->nnz == 0) {
        return GrB_SUCCESS;
    }

    GrB_Index total_edges = 0;
    for (GrB_Index q = 0; q < v->nnz; q++) {
        if (v->visited[q >> 6] & (UINT64_C(1) << (q & 63))) {
            total_edges++;
        }
    }
    if (total_edges == 0) {
        return GrB_SUCCESS;
    }

    GrB_Info info = GrB_SUCCESS;
    GrB_Index *rows = NULL;
    GrB_Index *cols = NULL;
    bool *bool_values = NULL;

    info = LAGraph_Malloc((void **)&rows, total_edges, sizeof(GrB_Index), NULL);
    if (info != GrB_SUCCESS) {
        goto build_cleanup;
    }
    info = LAGraph_Malloc((void **)&cols, total_edges, sizeof(GrB_Index), NULL);
    if (info != GrB_SUCCESS) {
        goto build_cleanup;
    }
    info = LAGraph_Malloc((void **)&bool_values, total_edges, sizeof(bool), NULL);
    if (info != GrB_SUCCESS) {
        goto build_cleanup;
    }

    GrB_Index edge_idx = 0;
    for (GrB_Index h = 0; h < v->nvec; h++) {
        GrB_Index row = v->Ah[h];
        for (GrB_Index q = v->Ap[h]; q < v->Ap[h + 1]; q++) {
            if (v->visited[q >> 6] & (UINT64_C(1) << (q & 63))) {
                rows[edge_idx] = row;
                cols[edge_idx] = v->Aj[q];
                bool_values[edge_idx] = true;
                edge_idx++;
            }
        }
    }

    info = GrB_Matrix_new(out, GrB_BOOL, n, n);
    if (info == GrB_SUCCESS) {
        info = GrB_Matrix_build_BOOL(*out, rows, cols, bool_values, total_edges, GrB_LOR);
    }

build_cleanup:
    LAGraph_Free((void **)&rows, NULL);
    LAGraph_Free((void **)&cols, NULL);
    LAGraph_Free((void **)&bool_values, NULL);
    return info;
}

// --- Core BFS Worklist Algorithm ---

// Initializes the starting BFS frontier from either all non-diagonal entries of
// R[start_nonterm] or the intersection with the explicit `pairs` mask.
static GrB_Info cfl_seed_frontier(const PathsView *fast_paths, size_t start_nonterm,
                                  GrB_Index n, GrB_Matrix pairs, CFL_Frontier *cur) {
    const PathsView *start_view = &fast_paths[start_nonterm];

    if (pairs == NULL) {
        if (!start_view->open) {
            return GrB_SUCCESS;
        }
        for (GrB_Index h = 0; h < start_view->nvec; h++) {
            GrB_Index i = start_view->Ah[h];
            for (GrB_Index pos = start_view->Ap[h]; pos < start_view->Ap[h + 1]; pos++) {
                GrB_Index j = start_view->Aj[pos];
                if (i == j) {
                    continue;
                }
                GrB_Info info = cfl_frontier_claim_pair_serial(
                    fast_paths, (int32_t)start_nonterm, i, j, pos, cur);
                if (info != GrB_SUCCESS) {
                    return info;
                }
            }
        }
        return GrB_SUCCESS;
    }

    GrB_Index nz = 0;
    GrB_Info info = GrB_Matrix_nvals(&nz, pairs);
    if (info != GrB_SUCCESS) {
        return info;
    }

    GrB_Index *pair_rows = NULL;
    GrB_Index *pair_cols = NULL;
    bool *pair_vals = NULL;
    GrB_Index alloc_nz = nz ? nz : 1;

    info = LAGraph_Malloc((void **)&pair_rows, alloc_nz, sizeof(GrB_Index), NULL);
    if (info != GrB_SUCCESS) {
        goto seed_cleanup;
    }
    info = LAGraph_Malloc((void **)&pair_cols, alloc_nz, sizeof(GrB_Index), NULL);
    if (info != GrB_SUCCESS) {
        goto seed_cleanup;
    }
    info = LAGraph_Malloc((void **)&pair_vals, alloc_nz, sizeof(bool), NULL);
    if (info != GrB_SUCCESS) {
        goto seed_cleanup;
    }

    info = GrB_Matrix_extractTuples_BOOL(pair_rows, pair_cols, pair_vals, &nz, pairs);
    if (info != GrB_SUCCESS) {
        goto seed_cleanup;
    }

    for (GrB_Index z = 0; z < nz; z++) {
        if (pair_vals[z] && pair_rows[z] < n && pair_cols[z] < n) {
            GrB_Index pos;
            if (paths_view_find_elem(start_view, pair_rows[z], pair_cols[z], &pos)) {
                info =
                    cfl_frontier_claim_pair_serial(fast_paths, (int32_t)start_nonterm,
                                                   pair_rows[z], pair_cols[z], pos, cur);
                if (info != GrB_SUCCESS) {
                    goto seed_cleanup;
                }
            }
        }
    }

seed_cleanup:
    LAGraph_Free((void **)&pair_rows, NULL);
    LAGraph_Free((void **)&pair_cols, NULL);
    LAGraph_Free((void **)&pair_vals, NULL);
    return info;
}

// Evaluates terminal rules A -> a for source group (A, i) against sorted
// target columns `target_cols[0..m-1]`, marking matched graph edges in `adj_views`.
static inline void cfl_process_terminal_rules(const TermIndex *term_idx,
                                              const PathsView *adj_views, int32_t A,
                                              GrB_Index i, const GrB_Index *target_cols,
                                              size_t m, bool is_parallel) {
    size_t t_begin = term_idx->offset[A];
    size_t t_end = term_idx->offset[A + 1];

    for (size_t z = t_begin; z < t_end; z++) {
        int32_t a_sym = term_idx->rules[z].a;
        const PathsView *v_term = &adj_views[a_sym];
        GrB_Index l_term, h_term;

        if (!paths_view_find_row_range(v_term, i, &l_term, &h_term)) {
            continue;
        }

        size_t a_idx = 0;
        GrB_Index q = l_term;
        while (cfl_gallop_next_match(target_cols, m, &a_idx, v_term->Aj, h_term, &q)) {
            if (is_parallel) {
                cfl_bit_test_and_set_atomic(v_term->visited, q);
            } else {
                cfl_bit_test_and_set_serial(v_term->visited, q);
            }
            a_idx++;
            q++;
        }
    }
}

// Evaluates binary rules A -> B C for source group (A, i) against sorted
// target columns `target_cols[0..m-1]`, claiming witness pairs either into the
// thread-local buffer (is_parallel == true) or directly into `next` (false).
static inline GrB_Info
cfl_process_binary_rules(const BinaryIndex *bin_idx, const CFL_RowPresence *rp,
                         const PathsView *fast_paths, int32_t A, GrB_Index i,
                         const GrB_Index *target_cols, size_t m, bool is_parallel,
                         ThreadLocalWorklist *my_tls, CFL_Frontier *next) {
    size_t r_begin = bin_idx->offset[A];
    size_t r_end = bin_idx->offset[A + 1];
    size_t r = r_begin;

    while (r < r_end) {
        int32_t B = bin_idx->rules[r].B;
        size_t r_b_end = r + 1;
        while (r_b_end < r_end && bin_idx->rules[r_b_end].B == B) {
            r_b_end++;
        }

        if (row_presence_has(rp, B, i)) {
            const PathsView *v_b = &fast_paths[B];
            GrB_Index l_b, h_b;

            if (paths_view_find_row_range(v_b, i, &l_b, &h_b)) {
                for (GrB_Index p_b = l_b; p_b < h_b; p_b++) {
                    GrB_Index k = v_b->Aj[p_b];
                    bool hit_b = false;

                    for (size_t sub_r = r; sub_r < r_b_end; sub_r++) {
                        int32_t C = bin_idx->rules[sub_r].C;
                        if (!row_presence_has(rp, C, k)) {
                            continue;
                        }

                        const PathsView *v_c = &fast_paths[C];
                        GrB_Index l_c, h_c;

                        if (!paths_view_find_row_range(v_c, k, &l_c, &h_c)) {
                            continue;
                        }

                        size_t a_idx = 0;
                        GrB_Index q = l_c;
                        while (cfl_gallop_next_match(target_cols, m, &a_idx, v_c->Aj, h_c,
                                                     &q)) {
                            GrB_Info info =
                                is_parallel
                                    ? cfl_frontier_claim_pair_tls(
                                          fast_paths, C, k, target_cols[a_idx], q, my_tls)
                                    : cfl_frontier_claim_pair_serial(
                                          fast_paths, C, k, target_cols[a_idx], q, next);
                            if (info != GrB_SUCCESS) {
                                return info;
                            }
                            hit_b = true;
                            a_idx++;
                            q++;
                        }
                    }

                    if (hit_b) {
                        GrB_Info info =
                            is_parallel ? cfl_frontier_claim_pair_tls(fast_paths, B, i, k,
                                                                      p_b, my_tls)
                                        : cfl_frontier_claim_pair_serial(fast_paths, B, i,
                                                                         k, p_b, next);
                        if (info != GrB_SUCCESS) {
                            return info;
                        }
                    }
                }
            }
        }
        r = r_b_end;
    }

    return GrB_SUCCESS;
}

// Processes a single (A, i) group task across terminal and binary productions.
static inline GrB_Info cfl_process_task(
    const CFL_Task *task, const CFL_Frontier *cur, const PathsView *fast_paths,
    const PathsView *adj_views, const CFL_RowPresence *rp, const BinaryIndex *bin_idx,
    const TermIndex *term_idx, GrB_Index **target_cols_ptr, size_t *target_cap_ptr,
    bool is_parallel, ThreadLocalWorklist *my_tls, CFL_Frontier *next) {
    int32_t A = task->A;
    GrB_Index i = task->i;
    size_t m = task->count;

    if (m > *target_cap_ptr) {
        size_t ncap = cfl_grow_capacity(*target_cap_ptr, m);
        if (ncap < *target_cap_ptr || ncap > SIZE_MAX / sizeof(GrB_Index)) {
            return GrB_OUT_OF_MEMORY;
        }
        GrB_Info info = LAGraph_Realloc((void **)target_cols_ptr, ncap, *target_cap_ptr,
                                        sizeof(GrB_Index), NULL);
        if (info != GrB_SUCCESS) {
            return info;
        }
        *target_cap_ptr = ncap;
    }

    GrB_Index *target_cols = *target_cols_ptr;
    const CFL_VertexPair *src_pairs = &cur->q[A].v[task->start_offset];
    for (size_t k = 0; k < m; k++) {
        target_cols[k] = src_pairs[k].dst_node;
    }

    cfl_process_terminal_rules(term_idx, adj_views, A, i, target_cols, m, is_parallel);

    return cfl_process_binary_rules(bin_idx, rp, fast_paths, A, i, target_cols, m,
                                    is_parallel, my_tls, next);
}

// Core worklist algorithm performing BFS level processing, gallop-based joins,
// and rule evaluations.
static GrB_Info extract_edges_worklist(GrB_Matrix *edges, const GrB_Matrix *R,
                                       const GrB_Matrix *adj_matrices,
                                       size_t symbols_amount, GrB_Index n,
                                       size_t start_nonterm, const CFL_Triple *triples,
                                       size_t triples_count,
                                       const CFL_TermRule *terminal_rules,
                                       size_t terminal_count, GrB_Matrix pairs) {
    GrB_Info info = GrB_SUCCESS;
    PathsView *fast_paths = NULL;
    PathsView *adj_views = NULL;
    CFL_RowPresence rp = {0};
    BinaryIndex bin_idx = {0};
    TermIndex term_idx = {0};
    CFL_Frontier cur = {0}, next = {0};
    CFL_PairQueue tmp_sort_queue = {0};
    ThreadLocalWorklist *tls = NULL;
    size_t *sym_counts = NULL;
    size_t *sym_offsets = NULL;
    size_t *tls_hist = NULL;
    CFL_Task *tasks = NULL;
    size_t task_cap = 0;

    const size_t GRAIN = CFL_PARALLEL_GRAIN;

    if (!edges || !R || !adj_matrices || start_nonterm >= symbols_amount) {
        return GrB_NULL_POINTER;
    }

    int nthreads_outer = 1, nthreads_inner = 1;
    LAGraph_GetNumThreads(&nthreads_outer, &nthreads_inner, NULL);
    int num_threads = nthreads_outer * nthreads_inner;
    if (num_threads < 1) {
        num_threads = omp_get_max_threads();
    }

    info =
        LAGraph_Calloc((void **)&fast_paths, symbols_amount, sizeof(*fast_paths), NULL);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }
    info = LAGraph_Calloc((void **)&adj_views, symbols_amount, sizeof(*adj_views), NULL);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }
    info = LAGraph_Calloc((void **)&tls, (size_t)num_threads, sizeof(ThreadLocalWorklist),
                          NULL);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }
    info = LAGraph_Malloc((void **)&sym_counts, symbols_amount, sizeof(size_t), NULL);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }
    info = LAGraph_Malloc((void **)&sym_offsets, symbols_amount, sizeof(size_t), NULL);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }

    info = cfl_frontier_init(&cur, symbols_amount);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }

    info = cfl_frontier_init(&next, symbols_amount);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }

    info = build_binary_index(&bin_idx, triples, triples_count, symbols_amount);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }

    info = build_term_index(&term_idx, terminal_rules, terminal_count, symbols_amount);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }

    for (size_t a = 0; a < symbols_amount; a++) {
        if (R[a]) {
            info = paths_view_open(&fast_paths[a], R[a], n, true);
            if (info != GrB_SUCCESS) {
                goto cleanup;
            }
        }
    }

    for (size_t a = 0; a < symbols_amount; a++) {
        if (adj_matrices[a]) {
            info = paths_view_open(&adj_views[a], adj_matrices[a], n, true);
            if (info != GrB_SUCCESS) {
                goto cleanup;
            }
        }
    }

    info = init_row_presence(&rp, fast_paths, symbols_amount, n);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }

    info = cfl_seed_frontier(fast_paths, start_nonterm, n, pairs, &cur);
    if (info != GrB_SUCCESS) {
        goto cleanup;
    }

    if (cur.active_count > 0) {
        info = cfl_sort_pair_queue(&cur.q[start_nonterm], &tmp_sort_queue);
        if (info != GrB_SUCCESS) {
            goto cleanup;
        }
    }

    // Level-by-level processing of the frontier (BFS loop)
    while (cur.active_count > 0) {
        size_t task_count = 0;
        size_t total_task_pairs = 0;
        int err_info = GrB_SUCCESS;

        // 1. Form independent work tasks grouped by (A, i)
        for (size_t a = 0; a < cur.active_count; a++) {
            int32_t A = cur.active[a];
            CFL_PairQueue *qa = &cur.q[A];

            // A terminal claimed by a binary rule (X -> B t or X -> t C): it has no rules
            // of its own, so its claimed pairs are edges of the graph and are marked here.
            if (term_idx.offset[A] == term_idx.offset[A + 1] &&
                bin_idx.offset[A] == bin_idx.offset[A + 1] && adj_views[A].open) {
                PathsView *v_term = &adj_views[A];
                if (v_term->visited) {
                    int nth_term = (int)MIN((size_t)num_threads, qa->n / GRAIN);
                    if (nth_term <= 1) {
                        for (size_t idx = 0; idx < qa->n; idx++) {
                            GrB_Index q;
                            if (paths_view_find_elem(v_term, qa->v[idx].src_node,
                                                     qa->v[idx].dst_node, &q)) {
                                cfl_bit_test_and_set_serial(v_term->visited, q);
                            }
                        }
                    } else {
#pragma omp parallel for num_threads(nth_term)
                        for (size_t idx = 0; idx < qa->n; idx++) {
                            GrB_Index q;
                            if (paths_view_find_elem(v_term, qa->v[idx].src_node,
                                                     qa->v[idx].dst_node, &q)) {
                                cfl_bit_test_and_set_atomic(v_term->visited, q);
                            }
                        }
                    }
                }
                continue;
            }

            for (size_t idx = 0; idx < qa->n;) {
                GrB_Index i = qa->v[idx].src_node;
                size_t end = idx;
                while (end < qa->n && qa->v[end].src_node == i) {
                    end++;
                }

                if (task_count == task_cap) {
                    size_t ncap = task_cap ? task_cap * 2 : 1024;
                    if (ncap < task_cap || ncap > SIZE_MAX / sizeof(CFL_Task)) {
                        info = GrB_OUT_OF_MEMORY;
                        goto cleanup;
                    }
                    info = LAGraph_Realloc((void **)&tasks, ncap, task_cap,
                                           sizeof(CFL_Task), NULL);
                    if (info != GrB_SUCCESS) {
                        goto cleanup;
                    }
                    task_cap = ncap;
                }
                size_t m = end - idx;
                tasks[task_count++] = (CFL_Task){A, i, idx, m};
                total_task_pairs += m;
                idx = end;
            }
        }

        // 2. Execute tasks via work-proportional OpenMP threads or zero-TLS serial path
        int nth = (int)MIN((size_t)num_threads, total_task_pairs / GRAIN);

        if (nth <= 1) {
            GrB_Index *target_cols_buffer = NULL;
            size_t target_cols_cap = 0;

            for (size_t t = 0; t < task_count; t++) {
                info = cfl_process_task(&tasks[t], &cur, fast_paths, adj_views, &rp,
                                        &bin_idx, &term_idx, &target_cols_buffer,
                                        &target_cols_cap, false, NULL, &next);
                if (info != GrB_SUCCESS) {
                    LAGraph_Free((void **)&target_cols_buffer, NULL);
                    goto cleanup;
                }
            }
            LAGraph_Free((void **)&target_cols_buffer, NULL);

            for (size_t idx = 0; idx < next.active_count; idx++) {
                int32_t A = next.active[idx];
                info = cfl_sort_pair_queue(&next.q[A], &tmp_sort_queue);
                if (info != GrB_SUCCESS) {
                    goto cleanup;
                }
            }
        } else {
            for (int t = 0; t < nth; t++) {
                tls[t].n = 0;
            }

#pragma omp parallel num_threads(nth)
            {
                int tid = omp_get_thread_num();
                ThreadLocalWorklist *my_tls = &tls[tid];
                GrB_Index *local_target_cols = NULL;
                size_t local_target_cap = 0;

#pragma omp for schedule(dynamic, 1)
                for (size_t t = 0; t < task_count; t++) {
                    if (__atomic_load_n(&err_info, __ATOMIC_RELAXED) != GrB_SUCCESS) {
                        continue;
                    }
                    GrB_Info st = cfl_process_task(
                        &tasks[t], &cur, fast_paths, adj_views, &rp, &bin_idx, &term_idx,
                        &local_target_cols, &local_target_cap, true, my_tls, NULL);
                    if (st != GrB_SUCCESS) {
                        __atomic_store_n(&err_info, (int)st, __ATOMIC_RELAXED);
                    }
                }
                LAGraph_Free((void **)&local_target_cols, NULL);
            }

            if (err_info != GrB_SUCCESS) {
                info = (GrB_Info)err_info;
                goto cleanup;
            }

            // 3. Merge flat TLS buffers into next.q via Counting Sort by symbol A
            size_t total_generated = 0;
            for (int t = 0; t < nth; t++) {
                total_generated += tls[t].n;
            }

            next.active_count = 0;
            if (total_generated > 0) {
                int nth_count = (int)MIN((size_t)nth, total_generated / GRAIN);

                if (nth_count <= 1) {
                    memset(sym_counts, 0, symbols_amount * sizeof(size_t));
                    for (int t = 0; t < nth; t++) {
                        size_t cnt = tls[t].n;
                        const CFL_FlatPair *v = tls[t].v;
                        for (size_t k = 0; k < cnt; k++) {
                            sym_counts[v[k].A]++;
                        }
                    }

                    for (size_t A = 0; A < symbols_amount; A++) {
                        size_t count = sym_counts[A];
                        if (count > 0) {
                            next.active[next.active_count++] = (int32_t)A;
                            CFL_PairQueue *qA = &next.q[A];
                            info = cfl_pair_queue_reserve(qA, count);
                            if (info != GrB_SUCCESS) {
                                goto cleanup;
                            }
                            qA->n = count;
                            sym_offsets[A] = 0;
                        }
                    }

                    for (int t = 0; t < nth; t++) {
                        size_t cnt = tls[t].n;
                        const CFL_FlatPair *v = tls[t].v;
                        for (size_t k = 0; k < cnt; k++) {
                            int32_t A = v[k].A;
                            next.q[A].v[sym_offsets[A]++] =
                                (CFL_VertexPair){v[k].src_node, v[k].dst_node};
                        }
                    }
                } else {
                    if (!tls_hist) {
                        info = LAGraph_Malloc((void **)&tls_hist,
                                              (size_t)num_threads * symbols_amount,
                                              sizeof(size_t), NULL);
                        if (info != GrB_SUCCESS) {
                            goto cleanup;
                        }
                    }

#pragma omp parallel for num_threads(nth_count) schedule(static, 1)
                    for (int t = 0; t < nth; t++) {
                        size_t *my_hist = &tls_hist[(size_t)t * symbols_amount];
                        memset(my_hist, 0, symbols_amount * sizeof(size_t));
                        size_t cnt = tls[t].n;
                        const CFL_FlatPair *v = tls[t].v;
                        for (size_t k = 0; k < cnt; k++) {
                            my_hist[v[k].A]++;
                        }
                    }

                    for (size_t A = 0; A < symbols_amount; A++) {
                        size_t sum = 0;
                        for (int t = 0; t < nth; t++) {
                            size_t c = tls_hist[(size_t)t * symbols_amount + A];
                            tls_hist[(size_t)t * symbols_amount + A] = sum;
                            sum += c;
                        }
                        if (sum > 0) {
                            next.active[next.active_count++] = (int32_t)A;
                            CFL_PairQueue *qA = &next.q[A];
                            info = cfl_pair_queue_reserve(qA, sum);
                            if (info != GrB_SUCCESS) {
                                goto cleanup;
                            }
                            qA->n = sum;
                        }
                    }

#pragma omp parallel for num_threads(nth_count) schedule(static, 1)
                    for (int t = 0; t < nth; t++) {
                        size_t *my_off = &tls_hist[(size_t)t * symbols_amount];
                        size_t cnt = tls[t].n;
                        const CFL_FlatPair *v = tls[t].v;
                        for (size_t k = 0; k < cnt; k++) {
                            int32_t A = v[k].A;
                            next.q[A].v[my_off[A]++] =
                                (CFL_VertexPair){v[k].src_node, v[k].dst_node};
                        }
                    }
                }

                // 3a. Sort small symbol queues by (src_node, dst_node)
                size_t small_pairs_total = 0;
                size_t small_symbols_count = 0;
                for (size_t idx = 0; idx < next.active_count; idx++) {
                    size_t s = next.q[next.active[idx]].n;
                    if (s < BIG_SYMBOL_THRESHOLD) {
                        small_pairs_total += s;
                        small_symbols_count++;
                    }
                }

                int nth_3a = (int)MIN((size_t)num_threads, MIN(small_pairs_total / GRAIN,
                                                               small_symbols_count));
                if (nth_3a <= 1) {
                    for (size_t idx = 0; idx < next.active_count; idx++) {
                        int32_t A = next.active[idx];
                        if (next.q[A].n < BIG_SYMBOL_THRESHOLD) {
                            GrB_Info st =
                                cfl_sort_pair_queue(&next.q[A], &tmp_sort_queue);
                            if (st != GrB_SUCCESS) {
                                err_info = (int)st;
                                break;
                            }
                        }
                    }
                } else {
#pragma omp parallel num_threads(nth_3a)
                    {
                        CFL_PairQueue local_tmp_sort = {0};

#pragma omp for schedule(dynamic, 1)
                        for (size_t idx = 0; idx < next.active_count; idx++) {
                            int32_t A = next.active[idx];
                            if (next.q[A].n < BIG_SYMBOL_THRESHOLD) {
                                if (__atomic_load_n(&err_info, __ATOMIC_RELAXED) !=
                                    GrB_SUCCESS) {
                                    continue;
                                }
                                GrB_Info st =
                                    cfl_sort_pair_queue(&next.q[A], &local_tmp_sort);
                                if (st != GrB_SUCCESS) {
                                    __atomic_store_n(&err_info, (int)st,
                                                     __ATOMIC_RELAXED);
                                }
                            }
                        }
                        LAGraph_Free((void **)&local_tmp_sort.v, NULL);
                    }
                }

                // 3b. Sort large symbol queues using intra-symbol parallel radix sort
                for (size_t idx = 0; idx < next.active_count; idx++) {
                    int32_t A = next.active[idx];
                    if (next.q[A].n >= BIG_SYMBOL_THRESHOLD) {
                        if (err_info != GrB_SUCCESS) {
                            break;
                        }
                        GrB_Info st = cfl_sort_pair_queue_parallel(
                            &next.q[A], &tmp_sort_queue, num_threads);
                        if (st != GrB_SUCCESS) {
                            err_info = (int)st;
                            break;
                        }
                    }
                }

                if (err_info != GrB_SUCCESS) {
                    info = (GrB_Info)err_info;
                    goto cleanup;
                }
            }
        }

        // Reset current frontier queues and advance to the next BFS level
        for (size_t a = 0; a < cur.active_count; a++) {
            cur.q[cur.active[a]].n = 0;
        }
        cur.active_count = 0;

        CFL_Frontier t = cur;
        cur = next;
        next = t;
    }

    // Assemble final output matrices from adj_views visited bitmaps
    for (size_t a = 0; a < symbols_amount; a++) {
        info = cfl_build_edge_matrix_from_view(&edges[a], n, &adj_views[a]);
        if (info != GrB_SUCCESS) {
            goto cleanup;
        }
        if (edges[a] != NULL) {
            info = GrB_Matrix_wait(edges[a], GrB_MATERIALIZE);
            if (info != GrB_SUCCESS) {
                goto cleanup;
            }
        }
    }

cleanup:
    if (fast_paths) {
        for (size_t a = 0; a < symbols_amount; a++) {
            paths_view_close(&fast_paths[a]);
        }
        LAGraph_Free((void **)&fast_paths, NULL);
    }
    if (adj_views) {
        for (size_t a = 0; a < symbols_amount; a++) {
            paths_view_close(&adj_views[a]);
        }
        LAGraph_Free((void **)&adj_views, NULL);
    }
    if (tls) {
        for (int t = 0; t < num_threads; t++) {
            LAGraph_Free((void **)&tls[t].v, NULL);
        }
        LAGraph_Free((void **)&tls, NULL);
    }
    LAGraph_Free((void **)&sym_counts, NULL);
    LAGraph_Free((void **)&sym_offsets, NULL);
    LAGraph_Free((void **)&tls_hist, NULL);
    LAGraph_Free((void **)&tasks, NULL);
    free_row_presence(&rp);
    free_binary_index(&bin_idx);
    free_term_index(&term_idx);
    cfl_frontier_free(&cur, symbols_amount);
    cfl_frontier_free(&next, symbols_amount);
    LAGraph_Free((void **)&tmp_sort_queue.v, NULL);

    return info;
}

// Resolves pattern role IDs based on mask, rows, columns, and index offsets.
static inline int32_t pat_role_id(const LAGraph_Pat_role *role, int64_t mask,
                                  int64_t qrow, int64_t qcol, int64_t idx) {
    if (role->kind == LAGraph_PAT_SYM_PLAIN) {
        return role->base + (int32_t)idx;
    }
    return role->base + (int32_t)(mask * role->mask_stride + qrow * role->qrow_stride +
                                  qcol * role->qcol_stride + idx);
}

#define LG_FREE_WORK                                                                     \
    do {                                                                                 \
        LAGraph_Free((void **)&new_rules, NULL);                                         \
        LAGraph_Free((void **)&triples, NULL);                                           \
        LAGraph_Free((void **)&terminal_rules, NULL);                                    \
    } while (0)

// Validates and appends a binary CFL triple into the dynamically resizing triples buffer.
#define EMIT(pa, pb, pc)                                                                 \
    do {                                                                                 \
        int32_t a_ = (pa), b_ = (pb), c_ = (pc);                                         \
        if (a_ >= 0 && b_ >= 0 && c_ >= 0 && (size_t)a_ < symbols_amount &&              \
            (size_t)b_ < symbols_amount && (size_t)c_ < symbols_amount &&                \
            reach_matrices[a_] != NULL && reach_matrices[b_] != NULL &&                  \
            reach_matrices[c_] != NULL) {                                                \
            if (triples_count == triples_cap) {                                          \
                size_t ncap = triples_cap ? 2 * triples_cap : 64;                        \
                if (ncap < triples_cap || ncap > SIZE_MAX / sizeof(CFL_Triple)) {        \
                    info = GrB_OUT_OF_MEMORY;                                            \
                    goto cleanup;                                                        \
                }                                                                        \
                LG_TRY(LAGraph_Realloc((void **)&triples, ncap, triples_cap,             \
                                       sizeof(CFL_Triple), msg));                        \
                triples_cap = ncap;                                                      \
            }                                                                            \
            triples[triples_count++] = (CFL_Triple){a_, b_, c_};                         \
        }                                                                                \
    } while (0)

// Main entry point for parallel Context-Free Language edge extraction.
GrB_Info LAGraph_CFL_extract_edges(GrB_Matrix *edges, const GrB_Matrix *reach_matrices,
                                   const GrB_Matrix *adj_matrices, size_t symbols_amount,
                                   const LAGraph_rule_EWCNF *rules, size_t rules_count,
                                   size_t start_nonterm, const GrB_Matrix pairs,
                                   char *msg) {
    LG_CLEAR_MSG;
    GrB_Info info = GrB_SUCCESS;

    LAGraph_rule_EWCNF *new_rules = NULL;
    size_t new_rules_count = 0;
    CFL_Triple *triples = NULL;
    size_t triples_count = 0, triples_cap = 0;
    CFL_TermRule *terminal_rules = NULL;
    size_t terminal_count = 0;
    GrB_Index n = 0;

    LG_ASSERT_MSG(edges != NULL, GrB_NULL_POINTER, "The edges array cannot be null.");
    LG_ASSERT_MSG(reach_matrices != NULL, GrB_NULL_POINTER,
                  "The reachability matrices array cannot be null.");
    LG_ASSERT_MSG(adj_matrices != NULL, GrB_NULL_POINTER,
                  "The adjacency matrices array cannot be null.");
    LG_ASSERT_MSG(rules != NULL || rules_count == 0, GrB_NULL_POINTER,
                  "The rules array cannot be null.");
    LG_ASSERT_MSG(start_nonterm < symbols_amount, GrB_INVALID_INDEX,
                  "Invalid start nonterminal.");

    for (size_t i = 0; i < symbols_amount; i++) {
        edges[i] = NULL;
    }

    if (reach_matrices[start_nonterm] == NULL) {
        goto cleanup;
    }

    for (size_t i = 0; i < symbols_amount; i++) {
        if (adj_matrices[i] != NULL) {
            GRB_TRY(GrB_Matrix_ncols(&n, adj_matrices[i]));
            break;
        }
    }
    if (n == 0) {
        GRB_TRY(GrB_Matrix_nrows(&n, reach_matrices[start_nonterm]));
    }

    // Filter out unreachable target pairs early when a pair mask is provided.
    if (pairs != NULL) {
        GrB_Matrix intersection = NULL;
        GRB_TRY(GrB_Matrix_new(&intersection, GrB_BOOL, n, n));

        GRB_TRY(GrB_Matrix_eWiseMult_BinaryOp(intersection, NULL, NULL, GrB_LAND,
                                              reach_matrices[start_nonterm], pairs,
                                              NULL));

        GrB_Index nz_common = 0;
        GRB_TRY(GrB_Matrix_nvals(&nz_common, intersection));
        GrB_free(&intersection);

        if (nz_common == 0) {
            goto cleanup;
        }
    }

    // Count total rules after expanding indexed rule templates.
    for (size_t i = 0; i < rules_count; i++) {
        new_rules_count += (rules[i].indexed_count == 0) ? 1 : rules[i].indexed_count;
    }
    LG_TRY(LAGraph_Calloc((void **)&new_rules, new_rules_count,
                          sizeof(LAGraph_rule_EWCNF), msg));

    // Explode indexed EWCNF rules into explicit non-indexed productions.
    size_t nr_idx = 0;
    for (size_t i = 0; i < rules_count; i++) {
        LAGraph_rule_EWCNF rule = rules[i];
        if (rule.indexed_count == 0) {
            new_rules[nr_idx++] = rule;
        } else {
            for (uint32_t rule_index = 0; rule_index < rule.indexed_count; rule_index++) {
                LAGraph_rule_EWCNF exploded_rule = rule;
                exploded_rule.indexed_count = 0;
                exploded_rule.indexed = 0;

                if (rule.nonterm != -1 && (rule.indexed & LAGraph_EWNCF_INDEX_NONTERM)) {
                    exploded_rule.nonterm = rule.nonterm + rule_index;
                }
                if (rule.prod_A != -1 && (rule.indexed & LAGraph_EWNCF_INDEX_PROD_A)) {
                    exploded_rule.prod_A = rule.prod_A + rule_index;
                }
                if (rule.prod_B != -1 && (rule.indexed & LAGraph_EWNCF_INDEX_PROD_B)) {
                    exploded_rule.prod_B = rule.prod_B + rule_index;
                }
                new_rules[nr_idx++] = exploded_rule;
            }
        }
    }

    // Expand binary rules (A -> B C) and pattern templates into flat CFL triples.
    for (size_t i = 0; i < new_rules_count; i++) {
        LAGraph_rule_EWCNF bin_rule = new_rules[i];
        if (!(bin_rule.prod_A != -1 && bin_rule.prod_B != -1)) {
            continue;
        }

        const LAGraph_rule_Pat *pat = bin_rule.pat;

        if (pat != NULL && pat->kind == LAGraph_PAT_CONV) {
            int64_t N = pat->masks;
            int64_t Rr = pat->states;
            int64_t K = pat->idx_count;

            if (pat->element == LAGraph_PAT_ALL_ELEMENTS) {
                for (int64_t m = 0; m < N; m++) {
                    for (int64_t im = 0; im < N; im++) {
                        for (int64_t qs = 0; qs < Rr; qs++) {
                            for (int64_t qm = 0; qm < Rr; qm++) {
                                for (int64_t qe = 0; qe < Rr; qe++) {
                                    for (int64_t k = 0; k < K; k++) {
                                        int32_t cur_A =
                                            pat_role_id(&pat->role[0], m, qs, qe, 0);
                                        int32_t cur_pA =
                                            pat_role_id(&pat->role[1], im, qs, qm, k);
                                        int32_t cur_pB =
                                            pat_role_id(&pat->role[2], m ^ im, qm, qe, 0);
                                        EMIT(cur_A, cur_pA, cur_pB);
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                int64_t el = pat->element;
                uint32_t st_count = pat->state ? pat->state->nnz : (uint32_t)Rr;

                for (int64_t m = 0; m < N; m++) {
                    for (uint32_t st = 0; st < st_count; st++) {
                        int64_t qs = pat->state ? pat->state->entries[st].row : st;
                        int64_t qmid = pat->state ? pat->state->entries[st].col : st;

                        for (int64_t qe = 0; qe < Rr; qe++) {
                            int32_t cur_A = pat_role_id(&pat->role[0], m, qs, qe, 0);
                            int32_t cur_pA = bin_rule.prod_A;
                            int32_t cur_pB =
                                pat_role_id(&pat->role[2], m ^ el, qmid, qe, 0);
                            EMIT(cur_A, cur_pA, cur_pB);
                        }
                    }
                }
            }
            continue;
        }

        if (pat != NULL && pat->kind == LAGraph_PAT_SCALE) {
            int64_t N = pat->masks;
            int64_t Rr = pat->states;

            for (int64_t m = 0; m < N; m++) {
                for (int64_t qs = 0; qs < Rr; qs++) {
                    for (int64_t qe = 0; qe < Rr; qe++) {
                        int32_t cur_A = pat_role_id(&pat->role[0], m, qs, qe, 0);
                        int32_t cur_pA = bin_rule.prod_A;
                        int32_t cur_pB = pat_role_id(&pat->role[2], m, qs, qe, 0);
                        EMIT(cur_A, cur_pA, cur_pB);
                    }
                }
            }
            continue;
        }

        if (pat != NULL &&
            (pat->kind == LAGraph_PAT_LEFT || pat->kind == LAGraph_PAT_RIGHT)) {
            int64_t N = pat->masks;
            int64_t Rr = pat->states;
            int64_t off = bin_rule.nonterm - pat->role[0].base;

            if (off < 0 || off >= (int64_t)pat->idx_count) {
                continue;
            }
            int64_t i_idx = off;

            for (int64_t im = 0; im < N; im++) {
                for (int64_t qs = 0; qs < Rr; qs++) {
                    for (int64_t qm = 0; qm < Rr; qm++) {
                        int32_t cur_A, cur_pA, cur_pB;

                        if (pat->kind == LAGraph_PAT_LEFT) {
                            cur_A = pat_role_id(&pat->role[0], im, qs, qm, i_idx);
                            cur_pA = bin_rule.prod_A;
                            cur_pB = pat_role_id(&pat->role[2], im, qs, qm, i_idx);
                        } else {
                            cur_A = pat_role_id(&pat->role[0], im, qs, qm, i_idx);
                            cur_pA = pat_role_id(&pat->role[1], im, qs, qm, 0);
                            cur_pB = bin_rule.prod_B;
                        }
                        EMIT(cur_A, cur_pA, cur_pB);
                    }
                }
            }
            continue;
        }

        EMIT(bin_rule.nonterm, bin_rule.prod_A, bin_rule.prod_B);
    }

    LG_TRY(LAGraph_Calloc((void **)&terminal_rules, new_rules_count ? new_rules_count : 1,
                          sizeof(CFL_TermRule), msg));

    for (size_t i = 0; i < new_rules_count; i++) {
        LAGraph_rule_EWCNF rule = new_rules[i];
        if (rule.prod_A != -1 && rule.prod_B == -1 && rule.nonterm >= 0 &&
            rule.prod_A >= 0 && (size_t)rule.nonterm < symbols_amount &&
            (size_t)rule.prod_A < symbols_amount) {
            terminal_rules[terminal_count++] = (CFL_TermRule){rule.nonterm, rule.prod_A};
        }
    }

    GRB_TRY(extract_edges_worklist(edges, reach_matrices, adj_matrices, symbols_amount, n,
                                   start_nonterm, triples, triples_count, terminal_rules,
                                   terminal_count, pairs));

cleanup:
    LG_FREE_WORK;
    return info;
}
