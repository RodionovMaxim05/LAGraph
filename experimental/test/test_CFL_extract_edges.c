//------------------------------------------------------------------------------
// LAGraph/experimental/test/test_CFL_extract_edges.c: test cases for Context-Free
// Language Reachability Edge Extraction
//------------------------------------------------------------------------------

#include <LAGraphX.h>
#include <LAGraph_test.h>
#include <LG_Xtest.h>
#include <LG_test.h>
#include <acutest.h>
#include <stdio.h>

#define run_reachability(mask)                                                           \
    LAGraph_CFL_reachability_adv(reach_matrices, adj_matrices,                           \
                                 grammar.terms_count + grammar.nonterms_count,           \
                                 grammar.rules, grammar.rules_count, msg, mask)

#define run_extract_edges(start_nt, pairs_mask)                                          \
    LAGraph_CFL_extract_edges(edges, reach_matrices, adj_matrices,                       \
                              grammar.terms_count + grammar.nonterms_count,              \
                              grammar.rules, grammar.rules_count, start_nt, pairs_mask,  \
                              msg)

#define check_extract_error(expected_err, start_nt, pairs_mask)                          \
    do {                                                                                 \
        GrB_Info _ret = run_extract_edges(start_nt, pairs_mask);                         \
        TEST_CHECK(_ret == (expected_err));                                              \
        TEST_MSG("Expected %d, got %d (%s)", (expected_err), _ret, msg);                 \
    } while (0)

#define check_edges_str(sym_idx, expected_str)                                           \
    do {                                                                                 \
        char *_actual = matrix_to_str(edges[sym_idx]);                                   \
        TEST_CHECK(strcmp((expected_str), _actual) == 0);                                \
        TEST_MSG("Symbol %zu mismatch. Expected: \"%s\", Actual: \"%s\"",                \
                 (size_t)(sym_idx), (expected_str), _actual);                            \
        LAGraph_Free((void **)&_actual, msg);                                            \
    } while (0)

#define check_nonterms_null()                                                            \
    do {                                                                                 \
        for (size_t _nt = 0; _nt < grammar.nonterms_count; _nt++) {                      \
            TEST_CHECK(edges[_nt] == NULL);                                              \
        }                                                                                \
    } while (0)

typedef struct {
    size_t nonterms_count;
    size_t terms_count;
    size_t rules_count;
    LAGraph_rule_EWCNF *rules;
} grammar_t;

static GrB_Matrix *adj_matrices = NULL;
static size_t n_adj_matrices = 0;
static GrB_Matrix *reach_matrices = NULL;
static GrB_Matrix *edges = NULL;
static grammar_t grammar = {0, 0, 0, NULL};
static char msg[LAGRAPH_MSG_LEN];

static void setup(void) {
    LAGraph_Init(msg);
}

static void teardown(void) {
    LAGraph_Finalize(msg);
}

static void init_buffers(void) {
    size_t total = grammar.nonterms_count + grammar.terms_count;
    LAGraph_Calloc((void **)&reach_matrices, total, sizeof(GrB_Matrix), msg);
    LAGraph_Calloc((void **)&edges, total, sizeof(GrB_Matrix), msg);
}

static void free_edges_only(void) {
    if (edges != NULL) {
        size_t total = grammar.nonterms_count + grammar.terms_count;
        for (size_t i = 0; i < total; i++) {
            GrB_free(&edges[i]);
        }
    }
}

static void free_workspace(void) {
    size_t total = grammar.nonterms_count + grammar.terms_count;

    if (adj_matrices != NULL) {
        for (size_t i = 0; i < n_adj_matrices; i++) {
            GrB_free(&adj_matrices[i]);
        }
    }
    LAGraph_Free((void **)&adj_matrices, msg);
    n_adj_matrices = 0;

    if (reach_matrices != NULL) {
        for (size_t i = 0; i < total; i++) {
            GrB_free(&reach_matrices[i]);
        }
    }
    LAGraph_Free((void **)&reach_matrices, msg);

    free_edges_only();
    LAGraph_Free((void **)&edges, msg);

    LAGraph_Free((void **)&grammar.rules, msg);
    grammar = (grammar_t){0, 0, 0, NULL};
}

static char *matrix_to_str(GrB_Matrix mat) {
    char *result_str = NULL;
    if (mat == NULL) {
        LAGraph_Calloc((void **)&result_str, 1, sizeof(char), msg);
        return result_str;
    }

    GrB_Index nnz = 0;
    OK(GrB_Matrix_nvals(&nnz, mat));
    if (nnz == 0) {
        LAGraph_Calloc((void **)&result_str, 1, sizeof(char), msg);
        return result_str;
    }

    GrB_Index *row = NULL;
    GrB_Index *col = NULL;
    LAGraph_Malloc((void **)&row, nnz, sizeof(GrB_Index), msg);
    LAGraph_Malloc((void **)&col, nnz, sizeof(GrB_Index), msg);

    OK(GrB_Matrix_extractTuples_BOOL(row, col, NULL, &nnz, mat));

    size_t buf_size = 24 * nnz + 1;
    LAGraph_Malloc((void **)&result_str, buf_size, sizeof(char), msg);
    result_str[0] = '\0';
    size_t pos = 0;
    for (size_t i = 0; i < nnz; i++) {
        pos += (size_t)snprintf(result_str + pos, buf_size - pos,
                                i == 0 ? "(%" PRIu64 ", %" PRIu64 ")"
                                       : " (%" PRIu64 ", %" PRIu64 ")",
                                row[i], col[i]);
    }

    LAGraph_Free((void **)&row, msg);
    LAGraph_Free((void **)&col, msg);

    return result_str;
}

//====================
// Grammars
//====================

// S -> aSb | ab in WCNF
// Terms: [4 a] [5 b]
// Nonterms: [0 S] [1 A] [2 B] [3 C]
// S -> AB [0 1 2 0]
// S -> AC [0 1 3 0]
// C -> SB [3 0 2 0]
// A -> a  [1 4 -1 0]
// B -> b  [2 5 -1 0]
static void init_grammar_aSb(void) {
    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 5, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] = (LAGraph_rule_EWCNF){0, 1, 2, 0, 0, NULL};
    rules[1] = (LAGraph_rule_EWCNF){0, 1, 3, 0, 0, NULL};
    rules[2] = (LAGraph_rule_EWCNF){3, 0, 2, 0, 0, NULL};
    rules[3] = (LAGraph_rule_EWCNF){1, 4, -1, 0, 0, NULL};
    rules[4] = (LAGraph_rule_EWCNF){2, 5, -1, 0, 0, NULL};

    grammar = (grammar_t){
        .nonterms_count = 4, .terms_count = 2, .rules_count = 5, .rules = rules};
}

// S -> aS | a | eps in WCNF
// Terms: [1 a]
// Nonterms: [0 S]
static void init_grammar_aS(void) {
    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 3, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] = (LAGraph_rule_EWCNF){0, 0, 0, 0, 0, NULL};
    rules[1] = (LAGraph_rule_EWCNF){0, 1, -1, 0, 0, NULL};
    rules[2] = (LAGraph_rule_EWCNF){0, -1, -1, 0, 0, NULL};

    grammar = (grammar_t){
        .nonterms_count = 1, .terms_count = 1, .rules_count = 3, .rules = rules};
}

// Terms: [0 a] [1 b_0] [2 b_1]
// Nonterms: [3 S_0] [4 S_1]
// S_i -> a b_i
static void init_indexed_grammar(void) {
    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 1, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] = (LAGraph_rule_EWCNF){
        3, 0, 1, 2, LAGraph_EWNCF_INDEX_NONTERM | LAGraph_EWNCF_INDEX_PROD_B, NULL};

    grammar = (grammar_t){
        .nonterms_count = 2, .terms_count = 3, .rules_count = 1, .rules = rules};
}

// Terms: [0 a_0] [1 a_1] [2 b_0] [3 b_1]
// Nonterms: [4 S_0] [5 S_1]
// S_i -> a_i b_i
static void init_indexed_grammar_2(void) {
    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 1, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] =
        (LAGraph_rule_EWCNF){4,
                             0,
                             2,
                             2,
                             LAGraph_EWNCF_INDEX_NONTERM | LAGraph_EWNCF_INDEX_PROD_A |
                                 LAGraph_EWNCF_INDEX_PROD_B,
                             NULL};

    grammar = (grammar_t){
        .nonterms_count = 2, .terms_count = 4, .rules_count = 1, .rules = rules};
}

// Complex grammar: aaaabbbb or aaabbb
// Terms: [25 a] [26 b]
// Nonterms: [0 S] [1..24 Sn]
static void init_grammar_complex(void) {
    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 26, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] = (LAGraph_rule_EWCNF){0, 1, 2, 0, 0, NULL};
    rules[1] = (LAGraph_rule_EWCNF){0, 15, 16, 0, 0, NULL};
    rules[2] = (LAGraph_rule_EWCNF){1, 3, 4, 0, 0, NULL};
    rules[3] = (LAGraph_rule_EWCNF){2, 5, 6, 0, 0, NULL};
    rules[4] = (LAGraph_rule_EWCNF){3, 7, 8, 0, 0, NULL};
    rules[5] = (LAGraph_rule_EWCNF){4, 9, 10, 0, 0, NULL};
    rules[6] = (LAGraph_rule_EWCNF){5, 11, 12, 0, 0, NULL};
    rules[7] = (LAGraph_rule_EWCNF){6, 13, 14, 0, 0, NULL};
    rules[8] = (LAGraph_rule_EWCNF){16, 17, 18, 0, 0, NULL};
    rules[9] = (LAGraph_rule_EWCNF){17, 19, 20, 0, 0, NULL};
    rules[10] = (LAGraph_rule_EWCNF){18, 21, 22, 0, 0, NULL};
    rules[11] = (LAGraph_rule_EWCNF){22, 23, 24, 0, 0, NULL};
    rules[12] = (LAGraph_rule_EWCNF){7, 25, -1, 0, 0, NULL};
    rules[13] = (LAGraph_rule_EWCNF){8, 25, -1, 0, 0, NULL};
    rules[14] = (LAGraph_rule_EWCNF){9, 25, -1, 0, 0, NULL};
    rules[15] = (LAGraph_rule_EWCNF){10, 25, -1, 0, 0, NULL};
    rules[16] = (LAGraph_rule_EWCNF){11, 26, -1, 0, 0, NULL};
    rules[17] = (LAGraph_rule_EWCNF){12, 26, -1, 0, 0, NULL};
    rules[18] = (LAGraph_rule_EWCNF){13, 26, -1, 0, 0, NULL};
    rules[19] = (LAGraph_rule_EWCNF){14, 26, -1, 0, 0, NULL};
    rules[20] = (LAGraph_rule_EWCNF){15, 25, -1, 0, 0, NULL};
    rules[21] = (LAGraph_rule_EWCNF){19, 25, -1, 0, 0, NULL};
    rules[22] = (LAGraph_rule_EWCNF){20, 25, -1, 0, 0, NULL};
    rules[23] = (LAGraph_rule_EWCNF){21, 26, -1, 0, 0, NULL};
    rules[24] = (LAGraph_rule_EWCNF){23, 26, -1, 0, 0, NULL};
    rules[25] = (LAGraph_rule_EWCNF){24, 26, -1, 0, 0, NULL};

    grammar = (grammar_t){
        .nonterms_count = 25, .terms_count = 2, .rules_count = 26, .rules = rules};
}

// S -> AB | c, A -> a, B -> b
// Terms: [3 a] [4 b] [5 c]
// Nonterms: [0 S] [1 A] [2 B]
static void init_grammar_ambiguous(void) {
    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 4, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] = (LAGraph_rule_EWCNF){0, 1, 2, 0, 0, NULL};
    rules[1] = (LAGraph_rule_EWCNF){0, 5, -1, 0, 0, NULL};
    rules[2] = (LAGraph_rule_EWCNF){1, 3, -1, 0, 0, NULL};
    rules[3] = (LAGraph_rule_EWCNF){2, 4, -1, 0, 0, NULL};

    grammar = (grammar_t){
        .nonterms_count = 3, .terms_count = 3, .rules_count = 4, .rules = rules};
}

// Mini Dyck parity grammar (k = 1, N = 2, R = 1, n_par = 1, n_bra = 1, normal)
// Nonterms: [0 S_0] [1 S_1] [2 A_0] [3 B_0] [4 M_0] [5 E_0] [6 E_1] [7 G_0] [8 G_1] [9 N]
// Terms: [10 (] [11 )] [12 [] [13 ]] [14 normal]
//
// Expanded productions (m in {0, 1}):
//   S_0 -> eps
//   S_m -> N S_m                (SCALE:   S_0 -> N S_0, S_1 -> N S_1)
//   S_m -> M_0 S_{m ^ 1}        (CONV el: S_0 -> M_0 S_1, S_1 -> M_0 S_0)
//   S_m -> E_{im} S_{m ^ im}    (CONV all:
//                                  S_0 -> E_0 S_0 | E_1 S_1
//                                  S_1 -> E_0 S_1 | E_1 S_0)
//   E_{im} -> A_0 G_{im}        (LEFT:    E_0 -> A_0 G_0, E_1 -> A_0 G_1)
//   G_{im} -> S_{im} B_0        (RIGHT:   G_0 -> S_0 B_0, G_1 -> S_1 B_0)
//   A_0 -> `(`
//   B_0 -> `)`
//   M_0 -> `[` | `]`
//   N   -> `normal`
static void init_grammar_pat_parity(void) {
    static const LAGraph_Pat_role S_role = {LAGraph_PAT_SYM_S, 0, 1, 0, 0};
    static const LAGraph_Pat_role E_role = {LAGraph_PAT_SYM_PATILY, 5, 1, 0, 1};
    static const LAGraph_Pat_role G_role = {LAGraph_PAT_SYM_PATILY, 7, 1, 0, 1};
    static const LAGraph_Pat_role plain = {LAGraph_PAT_SYM_PLAIN, 0, 0, 0, 0};

    static const LAGraph_rule_Pat pat_eps = {.kind = LAGraph_PAT_EPS,
                                             .group = LAGraph_PAT_GROUP_XOR,
                                             .masks = 2,
                                             .states = 1,
                                             .idx_count = 1,
                                             .role = {S_role, plain, plain},
                                             .block_symbol = 0};
    static const LAGraph_rule_Pat pat_scale = {.kind = LAGraph_PAT_SCALE,
                                               .group = LAGraph_PAT_GROUP_XOR,
                                               .masks = 2,
                                               .states = 1,
                                               .idx_count = 1,
                                               .role = {S_role, plain, S_role}};
    static const LAGraph_rule_Pat pat_conv_el = {.kind = LAGraph_PAT_CONV,
                                                 .group = LAGraph_PAT_GROUP_XOR,
                                                 .masks = 2,
                                                 .states = 1,
                                                 .idx_count = 1,
                                                 .role = {S_role, plain, S_role},
                                                 .element = 1};
    static const LAGraph_rule_Pat pat_left = {.kind = LAGraph_PAT_LEFT,
                                              .group = LAGraph_PAT_GROUP_XOR,
                                              .masks = 2,
                                              .states = 1,
                                              .idx_count = 1,
                                              .role = {E_role, plain, G_role}};
    static const LAGraph_rule_Pat pat_right = {.kind = LAGraph_PAT_RIGHT,
                                               .group = LAGraph_PAT_GROUP_XOR,
                                               .masks = 2,
                                               .states = 1,
                                               .idx_count = 1,
                                               .role = {G_role, S_role, plain}};
    static const LAGraph_rule_Pat pat_conv_all = {.kind = LAGraph_PAT_CONV,
                                                  .group = LAGraph_PAT_GROUP_XOR,
                                                  .masks = 2,
                                                  .states = 1,
                                                  .idx_count = 1,
                                                  .role = {S_role, E_role, S_role},
                                                  .element = LAGraph_PAT_ALL_ELEMENTS};

    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 11, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] = (LAGraph_rule_EWCNF){0, -1, -1, 0, 0, &pat_eps};
    rules[1] = (LAGraph_rule_EWCNF){9, 14, -1, 0, 0, NULL};
    rules[2] = (LAGraph_rule_EWCNF){0, 9, 0, 0, 0, &pat_scale};
    rules[3] = (LAGraph_rule_EWCNF){2, 10, -1, 0, 0, NULL};
    rules[4] = (LAGraph_rule_EWCNF){3, 11, -1, 0, 0, NULL};
    rules[5] = (LAGraph_rule_EWCNF){4, 12, -1, 0, 0, NULL};
    rules[6] = (LAGraph_rule_EWCNF){4, 13, -1, 0, 0, NULL};
    rules[7] = (LAGraph_rule_EWCNF){0, 4, 0, 0, 0, &pat_conv_el};
    rules[8] =
        (LAGraph_rule_EWCNF){5,
                             2,
                             7,
                             1,
                             LAGraph_EWNCF_INDEX_NONTERM | LAGraph_EWNCF_INDEX_PROD_A |
                                 LAGraph_EWNCF_INDEX_PROD_B,
                             &pat_left};
    rules[9] = (LAGraph_rule_EWCNF){
        7, 0, 3, 1, LAGraph_EWNCF_INDEX_NONTERM | LAGraph_EWNCF_INDEX_PROD_B, &pat_right};
    rules[10] = (LAGraph_rule_EWCNF){0, 5, 0, 0, 0, &pat_conv_all};

    grammar = (grammar_t){
        .nonterms_count = 10, .terms_count = 5, .rules_count = 11, .rules = rules};
}

// 2-state automaton grammar accepting a b* (N = 1, R = 2)
// Nonterms: [0 S] [1 Eps] [2 S_{0,0}] [3 S_{0,1}] [4 S_{1,0}] [5 S_{1,1}] [6 A] [7 B]
// Terms: [8 a] [9 b]
//
// Expanded productions (state transitions: 0 -a-> 1, 1 -b-> 1; qe in {0, 1}):
//   S       -> S_{0,1} Eps           (PROJECT block_symbol = S_{0,1})
//   Eps     -> eps
//   S_{0,0} -> eps                   (EPS)
//   S_{1,1} -> eps                   (EPS)
//   S_{0,qe}-> A S_{1,qe}            (CONV state: S_{0,0} -> A S_{1,0},
//                                                 S_{0,1} -> A S_{1,1})
//   S_{1,qe}-> B S_{1,qe}            (CONV state: S_{1,0} -> B S_{1,0},
//                                                 S_{1,1} -> B S_{1,1})
//   A       -> a
//   B       -> b
static void init_grammar_pat_states(void) {
    static const LAGraph_Pat_role S_role = {LAGraph_PAT_SYM_S, 2, 4, 2, 1};
    static const LAGraph_Pat_role plain = {LAGraph_PAT_SYM_PLAIN, 0, 0, 0, 0};
    static const LAGraph_Pat_state_entry st_a_entry = {.row = 0, .col = 1};
    static const LAGraph_Pat_state_entry st_b_entry = {.row = 1, .col = 1};
    static const LAGraph_Pat_state_map st_a_map = {.nnz = 1, .entries = &st_a_entry};
    static const LAGraph_Pat_state_map st_b_map = {.nnz = 1, .entries = &st_b_entry};

    static const LAGraph_rule_Pat pat_proj = {.kind = LAGraph_PAT_PROJECT,
                                              .group = LAGraph_PAT_GROUP_XOR,
                                              .masks = 1,
                                              .states = 2,
                                              .idx_count = 1,
                                              .role = {plain, S_role, plain},
                                              .block_symbol = 3};
    static const LAGraph_rule_Pat pat_eps_0 = {.kind = LAGraph_PAT_EPS,
                                               .group = LAGraph_PAT_GROUP_XOR,
                                               .masks = 1,
                                               .states = 2,
                                               .idx_count = 1,
                                               .role = {S_role, plain, plain},
                                               .block_symbol = 2};
    static const LAGraph_rule_Pat pat_eps_1 = {.kind = LAGraph_PAT_EPS,
                                               .group = LAGraph_PAT_GROUP_XOR,
                                               .masks = 1,
                                               .states = 2,
                                               .idx_count = 1,
                                               .role = {S_role, plain, plain},
                                               .block_symbol = 5};
    static const LAGraph_rule_Pat pat_conv_a = {.kind = LAGraph_PAT_CONV,
                                                .group = LAGraph_PAT_GROUP_XOR,
                                                .masks = 1,
                                                .states = 2,
                                                .idx_count = 1,
                                                .role = {S_role, plain, S_role},
                                                .element = 0,
                                                .state = &st_a_map};
    static const LAGraph_rule_Pat pat_conv_b = {.kind = LAGraph_PAT_CONV,
                                                .group = LAGraph_PAT_GROUP_XOR,
                                                .masks = 1,
                                                .states = 2,
                                                .idx_count = 1,
                                                .role = {S_role, plain, S_role},
                                                .element = 0,
                                                .state = &st_b_map};

    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 8, sizeof(LAGraph_rule_EWCNF), msg);

    rules[0] = (LAGraph_rule_EWCNF){1, -1, -1, 0, 0, NULL};
    rules[1] = (LAGraph_rule_EWCNF){0, 3, 1, 0, 0, &pat_proj};
    rules[2] = (LAGraph_rule_EWCNF){2, -1, -1, 0, 0, &pat_eps_0};
    rules[3] = (LAGraph_rule_EWCNF){5, -1, -1, 0, 0, &pat_eps_1};
    rules[4] = (LAGraph_rule_EWCNF){6, 8, -1, 0, 0, NULL};
    rules[5] = (LAGraph_rule_EWCNF){7, 9, -1, 0, 0, NULL};
    rules[6] = (LAGraph_rule_EWCNF){2, 6, 2, 0, 0, &pat_conv_a};
    rules[7] = (LAGraph_rule_EWCNF){2, 7, 2, 0, 0, &pat_conv_b};

    grammar = (grammar_t){
        .nonterms_count = 8, .terms_count = 2, .rules_count = 8, .rules = rules};
}

//====================
// Graphs
//====================

static void alloc_empty_adj_matrices(size_t N) {
    n_adj_matrices = grammar.nonterms_count + grammar.terms_count;
    LAGraph_Calloc((void **)&adj_matrices, n_adj_matrices, sizeof(GrB_Matrix), msg);
    for (size_t i = 0; i < n_adj_matrices; i++) {
        OK(GrB_Matrix_new(&adj_matrices[i], GrB_BOOL, N, N));
    }
}

// 0 -a-> 1 -a-> 2 -b-> 3 -b-> 4
static void init_graph_line(void) {
    alloc_empty_adj_matrices(5);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 2, 3));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 3, 4));
}

// 0 -a-> 1 -a-> 2 -a-> 0
// 0 -b-> 3 -b-> 0
static void init_graph_double_cycle(void) {
    alloc_empty_adj_matrices(4);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 2, 0));

    OK(GrB_Matrix_setElement(adj_matrices[b], true, 0, 3));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 3, 0));
}

// 0 -a-> 1 -a-> 2 -a-> 0
static void init_graph_one_cycle(void) {
    alloc_empty_adj_matrices(3);
    size_t a = grammar.nonterms_count + 0;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 2, 0));
}

// 0 -a-> 1 -a-> 2 -a-> 3 -a-> 4
// 3 -b-> 5 -b-> 6 -b-> 7
// 4 -b-> 3
static void init_graph_1(void) {
    alloc_empty_adj_matrices(8);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 2, 3));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 3, 4));

    OK(GrB_Matrix_setElement(adj_matrices[b], true, 3, 5));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 4, 3));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 5, 6));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 6, 7));
}

// Tree graph (N = 7)
static void init_graph_tree(void) {
    alloc_empty_adj_matrices(7);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 2));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 3, 5));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 4, 5));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 2, 6));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 5, 6));

    OK(GrB_Matrix_setElement(adj_matrices[b], true, 2, 0));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 2, 1));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 5, 3));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 5, 4));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 6, 2));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 6, 5));
}

// 0 -a-> 0 -b-> 1 -c-> 2
static void init_graph_2(void) {
    alloc_empty_adj_matrices(3);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;
    size_t c = grammar.nonterms_count + 2;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 0));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[c], true, 1, 2));
}

// 0 -a-> 1 -b_1-> 2
static void init_graph_5(void) {
    alloc_empty_adj_matrices(3);
    OK(GrB_Matrix_setElement(adj_matrices[0], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[2], true, 1, 2));
}

// 0 -a_0-> 1
// 0 -a_0-> 2
// 1 -a_0-> 2
// 1 -b_0-> 0
// 2 -b_0-> 1
static void init_graph_7(void) {
    alloc_empty_adj_matrices(3);
    OK(GrB_Matrix_setElement(adj_matrices[0], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[0], true, 0, 2));
    OK(GrB_Matrix_setElement(adj_matrices[0], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[2], true, 1, 0));
    OK(GrB_Matrix_setElement(adj_matrices[2], true, 2, 1));
}

// Diamond graph:
// 0 -a-> 1 -b-> 3
// 0 -a-> 2 -b-> 3
// dead-end (0, 4) and (5, 3)
static void init_graph_diamond(void) {
    alloc_empty_adj_matrices(6);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 2));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 4));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 1, 3));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 2, 3));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 5, 3));
}

// 0 -a-> 1 -b-> 2
// 0 -c-> 2
// 2 -a-> 3
// 2 -c-> 3
static void init_graph_ambiguous(void) {
    alloc_empty_adj_matrices(4);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;
    size_t c = grammar.nonterms_count + 2;

    OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[a], true, 2, 3));
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[c], true, 0, 2));
    OK(GrB_Matrix_setElement(adj_matrices[c], true, 2, 3));
}

// Sparse graph with wide vertex IDs (N = 512) and high out-degree at vertex 0
static void init_graph_sparse_wide(void) {
    const GrB_Index N = 512;
    alloc_empty_adj_matrices(N);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    for (GrB_Index r = 0; r < 10; r++) {
        OK(GrB_Matrix_setElement(adj_matrices[a], true, r, r + 1));
        OK(GrB_Matrix_setElement(adj_matrices[b], true, r + 1, N - 1));
    }
    for (GrB_Index c = 0; c < 9; c++) {
        OK(GrB_Matrix_setElement(adj_matrices[a], true, 0, 100 + c));
    }
    for (GrB_Index idx = 1; idx <= 22; idx++) {
        GrB_Index r = idx * 16;
        OK(GrB_Matrix_setElement(adj_matrices[a], true, r, r + 1));
        OK(GrB_Matrix_setElement(adj_matrices[b], true, r + 1, N - 1));
    }
}

// Dense directed ring (N = 32) with 3 outgoing a-edges per vertex and single b-edge
static void init_graph_dense_ring(void) {
    const GrB_Index N = 32;
    alloc_empty_adj_matrices(N);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    for (GrB_Index r = 0; r < N; r++) {
        OK(GrB_Matrix_setElement(adj_matrices[a], true, r, (r + 1) % N));
        OK(GrB_Matrix_setElement(adj_matrices[a], true, r, (r + 2) % N));
        OK(GrB_Matrix_setElement(adj_matrices[a], true, r, (r + 3) % N));
    }
    OK(GrB_Matrix_setElement(adj_matrices[b], true, 1, 10));
}

// Large complete bipartite layer (M x M a-edges) connected to K targets via b-edges
static void init_graph_large_bipartite(GrB_Index M, GrB_Index K) {
    const GrB_Index N = 2 * M + K;
    const GrB_Index nnz_a = M * M;
    alloc_empty_adj_matrices(N);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    GrB_Index *rows = NULL, *cols = NULL;
    bool *vals = NULL;
    LAGraph_Malloc((void **)&rows, nnz_a, sizeof(GrB_Index), msg);
    LAGraph_Malloc((void **)&cols, nnz_a, sizeof(GrB_Index), msg);
    LAGraph_Malloc((void **)&vals, nnz_a, sizeof(bool), msg);

    size_t idx = 0;
    for (GrB_Index i = 0; i < M; i++) {
        for (GrB_Index k = 0; k < M; k++) {
            rows[idx] = i;
            cols[idx] = M + k;
            vals[idx] = true;
            idx++;
        }
        OK(GrB_Matrix_setElement(adj_matrices[b], true, M + i, 2 * M + (i % K)));
    }
    OK(GrB_Matrix_build(adj_matrices[a], rows, cols, vals, nnz_a, GrB_LOR));

    LAGraph_Free((void **)&rows, msg);
    LAGraph_Free((void **)&cols, msg);
    LAGraph_Free((void **)&vals, msg);
}

// Complete 3-layer bipartite graph: M -> M (label a) -> M (label b)
static void init_graph_three_layer_bipartite(GrB_Index M) {
    alloc_empty_adj_matrices(3 * M);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    for (GrB_Index i = 0; i < M; i++) {
        for (GrB_Index k = 0; k < M; k++) {
            OK(GrB_Matrix_setElement(adj_matrices[a], true, i, M + k));
            OK(GrB_Matrix_setElement(adj_matrices[b], true, M + i, 2 * M + k));
        }
    }
}

// Star graph: M sources -a-> hub M -b-> M sinks
static void init_graph_star_hub(GrB_Index M) {
    alloc_empty_adj_matrices(2 * M + 1);
    size_t a = grammar.nonterms_count + 0;
    size_t b = grammar.nonterms_count + 1;

    for (GrB_Index i = 0; i < M; i++) {
        OK(GrB_Matrix_setElement(adj_matrices[a], true, i, M));
        OK(GrB_Matrix_setElement(adj_matrices[b], true, M, M + 1 + i));
    }
}

// Complete bipartite layer M -> M (symbol 0) connected to sink 2*M (symbol 2)
static void init_graph_indexed_bipartite(GrB_Index M) {
    alloc_empty_adj_matrices(2 * M + 1);
    for (GrB_Index i = 0; i < M; i++) {
        for (GrB_Index k = 0; k < M; k++) {
            OK(GrB_Matrix_setElement(adj_matrices[0], true, i, M + k));
        }
        OK(GrB_Matrix_setElement(adj_matrices[2], true, M + i, 2 * M));
    }
}

// 0 -(-> 1 -[-> 2 -normal-> 3 -)-> 4 -]-> 5
// 0 -[-> 5
// 0 -(-> 6 -[-> 7 -)-> 8
static void init_graph_pat_parity(void) {
    alloc_empty_adj_matrices(9);
    OK(GrB_Matrix_setElement(adj_matrices[10], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[12], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[14], true, 2, 3));
    OK(GrB_Matrix_setElement(adj_matrices[11], true, 3, 4));
    OK(GrB_Matrix_setElement(adj_matrices[13], true, 4, 5));

    OK(GrB_Matrix_setElement(adj_matrices[12], true, 0, 5));

    OK(GrB_Matrix_setElement(adj_matrices[10], true, 0, 6));
    OK(GrB_Matrix_setElement(adj_matrices[12], true, 6, 7));
    OK(GrB_Matrix_setElement(adj_matrices[11], true, 7, 8));
}

// 0 -a-> 1 -b-> 2 -a-> 3
// 0 -b-> 3
static void init_graph_pat_states(void) {
    alloc_empty_adj_matrices(4);
    OK(GrB_Matrix_setElement(adj_matrices[8], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[9], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[8], true, 2, 3));
    OK(GrB_Matrix_setElement(adj_matrices[9], true, 0, 3));
}

//====================
// Valid Test Cases
//====================

void test_CFL_extract_line(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    init_grammar_aSb();
    init_graph_line();
    // Add dead-end edges that cannot participate in any a^n b^n path
    // (vertex 0 has in-degree 0, vertex 4 has out-degree 0):
    OK(GrB_Matrix_setElement(adj_matrices[4], true, 0, 4));
    OK(GrB_Matrix_setElement(adj_matrices[5], true, 0, 4));
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    check_nonterms_null();
    check_edges_str(4, "(0, 1) (1, 2)");
    check_edges_str(5, "(2, 3) (3, 4)");

    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_double_cycle(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    init_grammar_aSb();
    init_graph_double_cycle();
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    check_nonterms_null();
    check_edges_str(4, "(0, 1) (1, 2) (2, 0)");
    check_edges_str(5, "(0, 3) (3, 0)");

    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_cycle_and_diagonal_filter(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    init_grammar_aS();
    init_graph_one_cycle();
    init_buffers();

    OK(run_reachability(15));
    OK(run_extract_edges(0, NULL));

    TEST_CHECK(edges[0] == NULL);
    check_edges_str(1, "(0, 1) (1, 2) (2, 0)");

    // Passing only diagonal pairs (i == j) must produce no extracted edges.
    free_edges_only();
    GrB_Matrix diag_pairs = NULL;
    OK(GrB_Matrix_new(&diag_pairs, GrB_BOOL, 3, 3));
    OK(GrB_Matrix_setElement(diag_pairs, true, 0, 0));
    OK(GrB_Matrix_setElement(diag_pairs, true, 1, 1));
    OK(GrB_Matrix_setElement(diag_pairs, true, 2, 2));

    OK(run_extract_edges(0, diag_pairs));
    TEST_CHECK(edges[0] == NULL);
    TEST_CHECK(edges[1] == NULL);

    GrB_free(&diag_pairs);
    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_tree_and_pairs_mask(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    init_grammar_aSb();
    init_graph_tree();
    init_buffers();

    OK(run_reachability(0));

    // 1. Full extraction (pairs == NULL)
    OK(run_extract_edges(0, NULL));
    check_edges_str(4, "(0, 2) (1, 2) (2, 6) (3, 5) (4, 5) (5, 6)");
    check_edges_str(5, "(2, 0) (2, 1) (5, 3) (5, 4) (6, 2) (6, 5)");

    // 2. Filtered by single target pair (2, 5): only 2 -a-> 6 -b-> 5 participates
    free_edges_only();
    GrB_Matrix pairs = NULL;
    OK(GrB_Matrix_new(&pairs, GrB_BOOL, 7, 7));
    OK(GrB_Matrix_setElement(pairs, true, 2, 5));

    OK(run_extract_edges(0, pairs));
    check_edges_str(4, "(2, 6)");
    check_edges_str(5, "(6, 5)");

    // 3. Disjoint target pair (0, 6) not in R[S]: all edges must be NULL
    free_edges_only();
    OK(GrB_Matrix_clear(pairs));
    OK(GrB_Matrix_setElement(pairs, true, 0, 6));

    OK(run_extract_edges(0, pairs));
    for (size_t i = 0; i < 6; i++) {
        TEST_CHECK(edges[i] == NULL);
    }

    GrB_free(&pairs);
    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_complex_grammar_with_pairs(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    init_grammar_complex();
    init_graph_1();
    init_buffers();

    OK(run_reachability(0));

    // All pairs: (0, 7) uses a^4 b^4, (1, 6) uses a^3 b^3 -> all 8 edges used
    OK(run_extract_edges(0, NULL));
    check_edges_str(25, "(0, 1) (1, 2) (2, 3) (3, 4)");
    check_edges_str(26, "(3, 5) (4, 3) (5, 6) (6, 7)");

    // Restricting to (1, 6) (a^3 b^3) must exclude (0, 1) and (6, 7)
    free_edges_only();
    GrB_Matrix pairs = NULL;
    OK(GrB_Matrix_new(&pairs, GrB_BOOL, 8, 8));
    OK(GrB_Matrix_setElement(pairs, true, 1, 6));

    OK(run_extract_edges(0, pairs));
    check_edges_str(25, "(1, 2) (2, 3) (3, 4)");
    check_edges_str(26, "(3, 5) (4, 3) (5, 6)");

    GrB_free(&pairs);
    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_self_loop_and_unused_label(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    init_grammar_aSb();
    grammar.terms_count = 3; // [4 a] [5 b] [6 c]
    init_graph_2();
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    // (0, 1) in R[S] uses self-loop a:(0, 0) and b:(0, 1); c:(1, 2) is unused
    check_edges_str(4, "(0, 0)");
    check_edges_str(5, "(0, 1)");
    TEST_CHECK(edges[6] == NULL);

    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_indexed_rules(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    // 1. S_i -> a b_i on graph 5 (0 -a-> 1 -b_1-> 2)
    init_indexed_grammar();
    init_graph_5();
    init_buffers();

    OK(run_reachability(0));

    // start_nonterm = 4 (S_1)
    OK(run_extract_edges(4, NULL));
    check_edges_str(0, "(0, 1)");
    TEST_CHECK(edges[1] == NULL);
    check_edges_str(2, "(1, 2)");
    TEST_CHECK(edges[3] == NULL);
    TEST_CHECK(edges[4] == NULL);

    // start_nonterm = 3 (S_0) has no reachable pairs -> all NULL
    free_edges_only();
    OK(run_extract_edges(3, NULL));
    for (size_t i = 0; i < 5; i++) {
        TEST_CHECK(edges[i] == NULL);
    }
    free_workspace();

    // 2. S_i -> a_i b_i on graph 7:
    // (0, 0) and (1, 1) are diagonal and skipped; only (0, 1) via 0 -a_0-> 2 -b_0-> 1
    // is extracted.
    init_indexed_grammar_2();
    init_graph_7();
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(4, NULL));
    check_edges_str(0, "(0, 2)");
    TEST_CHECK(edges[1] == NULL);
    check_edges_str(2, "(2, 1)");
    TEST_CHECK(edges[3] == NULL);
    TEST_CHECK(edges[4] == NULL);
    TEST_CHECK(edges[5] == NULL);
    free_workspace();

    teardown();
#endif
}

void test_CFL_extract_ambiguous_diamond(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    // 1. Diamond graph with S -> aSb (matches n = 1)
    init_grammar_aSb();
    init_graph_diamond();
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    check_nonterms_null();
    check_edges_str(4, "(0, 1) (0, 2)");
    check_edges_str(5, "(1, 3) (2, 3)");
    free_workspace();

    // 2. Ambiguous grammar: S -> AB | c
    init_grammar_ambiguous();
    init_graph_ambiguous();
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    TEST_CHECK(edges[0] == NULL);
    TEST_CHECK(edges[1] == NULL);
    TEST_CHECK(edges[2] == NULL);
    check_edges_str(3, "(0, 1)");
    check_edges_str(4, "(1, 2)");
    check_edges_str(5, "(0, 2) (2, 3)");

    // Restricting to pair (0, 2) keeps both derivations and drops (2, 3)
    free_edges_only();
    GrB_Matrix pairs = NULL;
    OK(GrB_Matrix_new(&pairs, GrB_BOOL, 4, 4));
    OK(GrB_Matrix_setElement(pairs, true, 0, 2));

    OK(run_extract_edges(0, pairs));
    check_edges_str(3, "(0, 1)");
    check_edges_str(4, "(1, 2)");
    check_edges_str(5, "(0, 2)");

    GrB_free(&pairs);
    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_sparse_and_dense_graphs(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    // 1. Sparse graph with wide vertex IDs and high out-degree
    init_grammar_aSb();
    init_graph_sparse_wide();
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    GrB_Index nnz_a = 0, nnz_b = 0;
    OK(GrB_Matrix_nvals(&nnz_a, edges[4]));
    OK(GrB_Matrix_nvals(&nnz_b, edges[5]));
    TEST_CHECK(edges[0] == NULL);
    TEST_CHECK(nnz_a == 32);
    TEST_CHECK(nnz_b == 32);
    free_workspace();

    // 2. Dense directed ring with overlapping paths
    init_grammar_aSb();
    init_graph_dense_ring();
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    TEST_CHECK(edges[0] == NULL);
    check_edges_str(4, "(0, 1) (30, 1) (31, 1)");
    check_edges_str(5, "(1, 10)");

    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_large_bipartite_parallel(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    int orig_outer = 1, orig_inner = 1;
    OK(LAGraph_GetNumThreads(&orig_outer, &orig_inner, msg));
    OK(LAGraph_SetNumThreads(4, 1, msg));

    // Large bipartite graph (> 1M edges) with 4 threads
    const GrB_Index M = 1025;
    const GrB_Index K = 16;
    init_grammar_aSb();
    init_graph_large_bipartite(M, K);
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    GrB_Index out_a = 0, out_b = 0;
    OK(GrB_Matrix_nvals(&out_a, edges[4]));
    OK(GrB_Matrix_nvals(&out_b, edges[5]));
    TEST_CHECK(edges[0] == NULL);
    TEST_CHECK(edges[1] == NULL);
    TEST_CHECK(out_a == M * M);
    TEST_CHECK(out_b == M);

    free_workspace();
    OK(LAGraph_SetNumThreads(orig_outer, orig_inner, msg));
    teardown();
#endif
}

void test_CFL_extract_parallel_topologies(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    int orig_outer = 1, orig_inner = 1;
    OK(LAGraph_GetNumThreads(&orig_outer, &orig_inner, msg));
    OK(LAGraph_SetNumThreads(4, 1, msg));

    const GrB_Index M = 130;

    // 1. Complete 3-layer bipartite graph
    init_grammar_aSb();
    init_graph_three_layer_bipartite(M);
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    GrB_Index out_a = 0, out_b = 0;
    OK(GrB_Matrix_nvals(&out_a, edges[4]));
    OK(GrB_Matrix_nvals(&out_b, edges[5]));
    TEST_CHECK(edges[0] == NULL);
    TEST_CHECK(out_a == M * M);
    TEST_CHECK(out_b == M * M);
    free_workspace();

    // 2. Indexed grammar S_i -> a b_i on dense bipartite graph
    init_indexed_grammar();
    init_graph_indexed_bipartite(M);
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(4, NULL));

    OK(GrB_Matrix_nvals(&out_a, edges[0]));
    OK(GrB_Matrix_nvals(&out_b, edges[2]));
    TEST_CHECK(edges[1] == NULL);
    TEST_CHECK(edges[3] == NULL);
    TEST_CHECK(edges[4] == NULL);
    TEST_CHECK(out_a == M * M);
    TEST_CHECK(out_b == M);
    free_workspace();

    // 3. Star graph with many paths sharing a single hub vertex
    init_grammar_aSb();
    init_graph_star_hub(M);
    init_buffers();

    OK(run_reachability(0));
    OK(run_extract_edges(0, NULL));

    OK(GrB_Matrix_nvals(&out_a, edges[4]));
    OK(GrB_Matrix_nvals(&out_b, edges[5]));
    TEST_CHECK(edges[0] == NULL);
    TEST_CHECK(out_a == M);
    TEST_CHECK(out_b == M);

    free_workspace();
    OK(LAGraph_SetNumThreads(orig_outer, orig_inner, msg));
    teardown();
#endif
}

void test_CFL_extract_pattern_rules(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    // OPT_EMPTY (1) | OPT_BLOCK (8) | OPT_PAT (16)
    const int8_t opt_pat = (1 << 0) | (1 << 3) | (1 << 4);

    // 1. Parity grammar: EPS, SCALE, CONV (element & ALL_ELEMENTS), LEFT, RIGHT
    init_grammar_pat_parity();
    init_graph_pat_parity();
    init_buffers();

    OK(run_reachability(opt_pat));
    OK(run_extract_edges(0, NULL));

    check_nonterms_null();
    check_edges_str(10, "(0, 1)");
    check_edges_str(11, "(3, 4)");
    check_edges_str(12, "(1, 2)");
    check_edges_str(13, "(4, 5)");
    check_edges_str(14, "(2, 3)");
    free_workspace();

    // 2. Automaton states grammar (a b*): PROJECT, EPS, and state-mapped CONV
    init_grammar_pat_states();
    init_graph_pat_states();
    init_buffers();

    OK(run_reachability(opt_pat));

    // Full extraction: keeps (0,1), (1,2), (2,3) and rejects invalid b-edge (0,3)
    OK(run_extract_edges(0, NULL));
    check_nonterms_null();
    check_edges_str(8, "(0, 1) (2, 3)");
    check_edges_str(9, "(1, 2)");

    // Filtered by target pair (0, 2): keeps only 0 -a-> 1 -b-> 2
    free_edges_only();
    GrB_Matrix pairs = NULL;
    OK(GrB_Matrix_new(&pairs, GrB_BOOL, 4, 4));
    OK(GrB_Matrix_setElement(pairs, true, 0, 2));

    OK(run_extract_edges(0, pairs));
    check_nonterms_null();
    check_edges_str(8, "(0, 1)");
    check_edges_str(9, "(1, 2)");

    GrB_free(&pairs);
    free_workspace();
    teardown();
#endif
}

void test_CFL_extract_invalid_args_and_edge_cases(void) {
#if LAGRAPH_SUITESPARSE
    setup();

    // 1. Null pointers and out-of-range start symbol
    init_grammar_aSb();
    init_graph_line();
    init_buffers();
    OK(run_reachability(0));

    size_t total = grammar.nonterms_count + grammar.terms_count;
    TEST_CHECK(LAGraph_CFL_extract_edges(NULL, reach_matrices, adj_matrices, total,
                                         grammar.rules, grammar.rules_count, 0, NULL,
                                         msg) == GrB_NULL_POINTER);
    TEST_CHECK(LAGraph_CFL_extract_edges(edges, NULL, adj_matrices, total, grammar.rules,
                                         grammar.rules_count, 0, NULL,
                                         msg) == GrB_NULL_POINTER);
    TEST_CHECK(LAGraph_CFL_extract_edges(edges, reach_matrices, NULL, total,
                                         grammar.rules, grammar.rules_count, 0, NULL,
                                         msg) == GrB_NULL_POINTER);
    TEST_CHECK(LAGraph_CFL_extract_edges(edges, reach_matrices, adj_matrices, total, NULL,
                                         grammar.rules_count, 0, NULL,
                                         msg) == GrB_NULL_POINTER);
    check_extract_error(GrB_INVALID_INDEX, total, NULL);

    // 2. Explicit false and empty pairs mask
    GrB_Matrix pairs = NULL;
    OK(GrB_Matrix_new(&pairs, GrB_BOOL, 5, 5));
    OK(GrB_Matrix_setElement(pairs, false, 0, 4));
    OK(GrB_Matrix_setElement(pairs, true, 1, 3));

    OK(run_extract_edges(0, pairs));
    check_edges_str(4, "(1, 2)");
    check_edges_str(5, "(2, 3)");

    free_edges_only();
    OK(GrB_Matrix_clear(pairs));
    OK(run_extract_edges(0, pairs));
    TEST_CHECK(edges[4] == NULL);
    GrB_free(&pairs);

    // 3. Pre-populated edges array, empty rules, and missing start reachability
    for (size_t i = 0; i < total; i++) {
        edges[i] = (GrB_Matrix)(size_t)1;
    }
    OK(LAGraph_CFL_extract_edges(edges, reach_matrices, adj_matrices, total, NULL, 0, 0,
                                 NULL, msg));
    for (size_t i = 0; i < total; i++) {
        TEST_CHECK(edges[i] == NULL);
    }

    GrB_free(&reach_matrices[0]);
    OK(run_extract_edges(0, NULL));
    for (size_t i = 0; i < total; i++) {
        TEST_CHECK(edges[i] == NULL);
    }
    free_workspace();

    // 4. Duplicate rules, missing intermediate reachability, and terminal start symbol
    LAGraph_rule_EWCNF *rules = NULL;
    LAGraph_Calloc((void **)&rules, 5, sizeof(LAGraph_rule_EWCNF), msg);
    rules[0] = (LAGraph_rule_EWCNF){0, 1, 2, 0, 0, NULL};
    rules[1] = (LAGraph_rule_EWCNF){0, 1, 2, 0, 0, NULL};
    rules[2] = (LAGraph_rule_EWCNF){0, 3, -1, 0, 0, NULL};
    rules[3] = (LAGraph_rule_EWCNF){0, 3, -1, 0, 0, NULL};
    rules[4] = (LAGraph_rule_EWCNF){1, 3, -1, 0, 0, NULL};
    grammar = (grammar_t){
        .nonterms_count = 3, .terms_count = 2, .rules_count = 5, .rules = rules};

    alloc_empty_adj_matrices(3);
    OK(GrB_Matrix_setElement(adj_matrices[3], true, 0, 1));
    OK(GrB_Matrix_setElement(adj_matrices[3], true, 1, 2));
    OK(GrB_Matrix_setElement(adj_matrices[4], true, 1, 2));
    init_buffers();
    OK(run_reachability(0));

    GrB_free(&reach_matrices[2]);
    OK(run_extract_edges(0, NULL));
    check_edges_str(3, "(0, 1) (1, 2)");
    TEST_CHECK(edges[4] == NULL);

    free_edges_only();
    OK(run_extract_edges(3, NULL));
    check_edges_str(3, "(0, 1) (1, 2)");

    free_workspace();
    teardown();
#endif
}

TEST_LIST = {
    {"CFL_extract_line", test_CFL_extract_line},
    {"CFL_extract_double_cycle", test_CFL_extract_double_cycle},
    {"CFL_extract_cycle_and_diagonal_filter", test_CFL_extract_cycle_and_diagonal_filter},
    {"CFL_extract_tree_and_pairs_mask", test_CFL_extract_tree_and_pairs_mask},
    {"CFL_extract_complex_grammar_with_pairs",
     test_CFL_extract_complex_grammar_with_pairs},
    {"CFL_extract_self_loop_and_unused_label",
     test_CFL_extract_self_loop_and_unused_label},
    {"CFL_extract_indexed_rules", test_CFL_extract_indexed_rules},
    {"CFL_extract_ambiguous_diamond", test_CFL_extract_ambiguous_diamond},
    {"CFL_extract_sparse_and_dense_graphs", test_CFL_extract_sparse_and_dense_graphs},
    {"CFL_extract_large_bipartite_parallel", test_CFL_extract_large_bipartite_parallel},
    {"CFL_extract_parallel_topologies", test_CFL_extract_parallel_topologies},
    {"CFL_extract_pattern_rules", test_CFL_extract_pattern_rules},
    {"CFL_extract_invalid_args_and_edge_cases",
     test_CFL_extract_invalid_args_and_edge_cases},
    {NULL, NULL}};
