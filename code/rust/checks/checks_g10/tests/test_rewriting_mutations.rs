//! Statement mutations of Rewriting that must fail to compile.
//!
//! Each mutation changes the step relation or a theorem statement of the shared rewriting base so
//! that the statement becomes false. A mutation that still compiles means the theorem did not carry
//! the content it claims. Gated like the other real-Lean mutation tests; LEAN_PATH points at the library build.
//!
//! Ported from `tests/test_rewriting_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/Computation/Rewriting.lean"],
    mutant_file: "RewritingMutant.lean",
    lake_build: None,
    timeout: Timeout::Env { var: "OMEGA_MUTATION_TIMEOUT", default: 600 },
    mutations: &[
        Mutation {
            label: "M1_step_drops_right_context",
            source: 0,
            old: "∃ u v l r, R l r ∧ w = u ++ l ++ v ∧ w' = u ++ r ++ v",
            new: "∃ u v l r, R l r ∧ w = u ++ l ++ v ∧ w' = u ++ r",
        },
        Mutation {
            label: "M2_single_reversed",
            source: 0,
            old: "(h : Step R a b) :\n    Reach R a b",
            new: "(h : Step R a b) :\n    Reach R b a",
        },
        Mutation {
            label: "M3_trans_reversed",
            source: 0,
            old: "(h1 : Reach R a b) (h2 : Reach R b c) : Reach R a c := by",
            new: "(h1 : Reach R a b) (h2 : Reach R b c) : Reach R c a := by",
        },
        Mutation {
            label: "M4_head_reversed",
            source: 0,
            old: "(hs : Step R a b) (h : Reach R b c) : Reach R a c :=",
            new: "(hs : Step R a b) (h : Reach R b c) : Reach R c a :=",
        },
        Mutation {
            label: "M5_step_context_swaps_sides",
            source: 0,
            old: "Step R (x ++ w ++ y) (x ++ w' ++ y) := by",
            new: "Step R (x ++ w ++ y) (y ++ w' ++ x) := by",
        },
        Mutation {
            label: "M6_reach_context_wrong_right",
            source: 0,
            old: "Reach R (x ++ w ++ y) (x ++ w' ++ y) := by",
            new: "Reach R (x ++ w ++ y) (x ++ w' ++ x) := by",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
