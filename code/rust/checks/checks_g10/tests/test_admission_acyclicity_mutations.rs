//! Statement mutations of AdmissionAcyclicity that must fail to compile.
//!
//! Each mutation weakens, strengthens, or drops one hypothesis of an admission
//! acyclicity or retention theorem. A mutation that still compiles means the
//! theorem did not carry the content it claims. Gated like the other real-Lean
//! mutation tests.
//!
//! Ported from `tests/test_admission_acyclicity_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Studies/AdmissionAcyclicity.lean"],
    mutant_file: "AdmissionAcyclicityMutant.lean",
    lake_build: Some("AdmissionAcyclicity"),
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_drop_keep_branch",
            source: 0,
            old: "    s = r ∨ regime4Measure r < regime4Measure s := by\n  cases it with\n",
            new: "    regime4Measure r < regime4Measure s := by\n  cases it with\n",
        },
        Mutation {
            label: "M2_reversal_to_self",
            source: 0,
            old: "    ¬ ∃ δ : List Item4, applyDelta4 U0_4 δ = some U1_4 := by\n",
            new: "    ¬ ∃ δ : List Item4, applyDelta4 U0_4 δ = some U0_4 := by\n",
        },
        Mutation {
            label: "M3_two_cycle_drop_distinct",
            source: 0,
            old: "    (roundtrip : ∀ x, decode (encode x) = x) (a b : α) (hab : a ≠ b)\n",
            new: "    (roundtrip : ∀ x, decode (encode x) = x) (a b : α)\n",
        },
        Mutation {
            label: "M4_repeat_not_identity",
            source: 0,
            old: "    applyItem4 U0_4 (.newInst 0 [0]) = some U0_4 ∧\n",
            new: "    applyItem4 U0_4 (.newInst 0 [0]) ≠ some U0_4 ∧\n",
        },
        Mutation {
            label: "M5_no_return_any_step",
            source: 0,
            old: "theorem properStep4_no_return (r : Regime4) : ¬ PlusStep ProperStep4 r r :=\n",
            new: "theorem properStep4_no_return (r : Regime4) :\n    ¬ PlusStep (fun a b => ∃ it : Item4, applyItem4 a it = some b) r r :=\n",
        },
        Mutation {
            label: "M6_retention_reversed",
            source: 0,
            old: "    (h : applyDelta4 r δ = some s) (hi : i ∈ r.insts) : i ∈ s.insts := by\n  induction δ generalizing r with\n",
            new: "    (h : applyDelta4 r δ = some s) (hi : i ∈ s.insts) : i ∈ r.insts := by\n  induction δ generalizing r with\n",
        },
        Mutation {
            label: "M7_cycle_drop_backward",
            source: 0,
            old: "    (hf : applyDelta4 r forward = some s) (hb : applyDelta4 s backward = some r) :\n    s = r := by\n",
            new: "    (hf : applyDelta4 r forward = some s) :\n    s = r := by\n",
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
