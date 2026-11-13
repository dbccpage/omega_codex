//! Statement mutations of GeneralBoundaryCancellation that must fail to compile.
//!
//! Each mutation changes one stated value or one sign/index of a cancellation
//! statement or of a negative fixture. A mutation that still compiles means the
//! statement did not carry the content it claims. Gated like the other real-Lean
//! mutation tests.
//!
//! Ported from `tests/test_general_boundary_cancellation_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/WitnessedDifference/GeneralBoundaryCancellation.lean"],
    mutant_file: "GeneralBoundaryCancellationMutant.lean",
    lake_build: Some("WitnessedDifference.GeneralBoundaryCancellation"),
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_composite_nonzero",
            source: 0,
            old: "    coeffN τ (pushN (bdN σ)) = 0 := by\n  rw [coeff_rect]\n",
            new: "    coeffN τ (pushN (bdN σ)) = 1 := by\n  rw [coeff_rect]\n",
        },
        Mutation {
            label: "M2_signless_dim2_cancels",
            source: 0,
            old: "    coeffN [0] (pushNoSign (bdNoSign [0, 1, 2])) = 2 ∧\n",
            new: "    coeffN [0] (pushNoSign (bdNoSign [0, 1, 2])) = 0 ∧\n",
        },
        Mutation {
            label: "M3_signless_dim3_cancels",
            source: 0,
            old: "    coeffN [0, 1] (pushNoSign (bdNoSign [0, 1, 2, 3])) = 2 ∧\n",
            new: "    coeffN [0, 1] (pushNoSign (bdNoSign [0, 1, 2, 3])) = 0 ∧\n",
        },
        Mutation {
            label: "M4_signed_dim2_nonzero",
            source: 0,
            old: "    coeffN [1] (pushN (bdN [0, 1, 2])) = 0 ∧\n",
            new: "    coeffN [1] (pushN (bdN [0, 1, 2])) = 2 ∧\n",
        },
        Mutation {
            label: "M5_pseudo_cell_slot_two",
            source: 0,
            old: "    ((pushN (bdN [0, 0, 1])).filter (fun p => p.2 == [0])).length = 4 ∧\n",
            new: "    ((pushN (bdN [0, 0, 1])).filter (fun p => p.2 == [0])).length = 2 ∧\n",
        },
        Mutation {
            label: "M6_pseudo_cell_ascending",
            source: 0,
            old: "    ascB [0, 0, 1] = false ∧\n",
            new: "    ascB [0, 0, 1] = true ∧\n",
        },
        Mutation {
            label: "M7_pseudo_cell_facets_distinct",
            source: 0,
            old: "    ([0, 0, 1] : List Nat).eraseIdx 0\n      = ([0, 0, 1] : List Nat).eraseIdx 1 ∧\n",
            new: "    ([0, 0, 1] : List Nat).eraseIdx 0\n      = ([0, 0, 1] : List Nat).eraseIdx 2 ∧\n",
        },
        Mutation {
            label: "M8_sign_pair_same_sign",
            source: 0,
            old: "    sgn b * sgn a + sgn a * sgn (b - 1) = 0 :=\n",
            new: "    sgn b * sgn a - sgn a * sgn (b - 1) = 0 :=\n",
        },
        Mutation {
            label: "M9_swap_unshifted",
            source: 0,
            old: "    (l.eraseIdx b).eraseIdx a = (l.eraseIdx a).eraseIdx (b - 1) :=\n",
            new: "    (l.eraseIdx b).eraseIdx a = (l.eraseIdx a).eraseIdx b :=\n",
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
