//! Statement mutations of LocalToGlobalConfluence that must fail to compile.
//!
//! Each mutation weakens, strengthens, or drops one hypothesis of a confluence
//! theorem or flips a fixture verdict. A mutation that still compiles means the
//! theorem did not carry the content it claims. Gated like the other real-Lean
//! mutation tests.
//!
//! Ported from `tests/test_local_to_global_confluence_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/WitnessedDifference/LocalToGlobalConfluence.lean"],
    mutant_file: "LocalToGlobalConfluenceMutant.lean",
    lake_build: Some("WitnessedDifference.LocalToGlobalConfluence"),
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_newman_without_termination",
            source: 0,
            old: "    (h_term : IsTerminating Step) (h_lc : IsLocallyConfluent Step) :\n    IsConfluent Step := by\n",
            new: "    (h_lc : IsLocallyConfluent Step) :\n    IsConfluent Step := by\n",
        },
        Mutation {
            label: "M2_fixture_confluent",
            source: 0,
            old: "theorem kleene_not_confluent : ¬ IsConfluent kleeneStep := by\n",
            new: "theorem kleene_not_confluent : IsConfluent kleeneStep := by\n",
        },
        Mutation {
            label: "M3_fixture_terminating",
            source: 0,
            old: "theorem kleene_not_terminating : ¬ IsTerminating kleeneStep := by\n",
            new: "theorem kleene_not_terminating : IsTerminating kleeneStep := by\n",
        },
        Mutation {
            label: "M4_eqv_joinable_without_confluence",
            source: 0,
            old: "    (h_conf : IsConfluent Step) (x y : C) : Eqv Step x y ↔ Joinable Step x y :=\n",
            new: "    (x y : C) : Eqv Step x y ↔ Joinable Step x y :=\n",
        },
        Mutation {
            label: "M5_normal_form_unique_drop_nf",
            source: 0,
            old: "    (hnf₁ : IsNormalForm Step n₁) (hnf₂ : IsNormalForm Step n₂) : n₁ = n₂ := by\n",
            new: "    (hnf₁ : IsNormalForm Step n₁) : n₁ = n₂ := by\n",
        },
        Mutation {
            label: "M6_minimizer_elimination_drop_confluence",
            source: 0,
            old: "    (h_conf : IsConfluent Step) {x y n_x n_y : C}\n",
            new: "    {x y n_x n_y : C}\n",
        },
        Mutation {
            label: "M7_subsumption_drop_normal_form",
            source: 0,
            old: "    (hx : ReflTransStep Step x n) (hnf : IsNormalForm Step n) : M.select x = n :=\n",
            new: "    (hx : ReflTransStep Step x n) : M.select x = n :=\n",
        },
        Mutation {
            label: "M8_terminal_any_reach",
            source: 0,
            old: "    (hnf : IsNormalForm Step x) (hr : ReflTransStep Step x z) : x = z := by\n",
            new: "    (hr : ReflTransStep Step x z) : x = z := by\n",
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
