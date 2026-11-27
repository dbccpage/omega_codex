//! Statement mutations of PointedInitiality that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, or a negative fixture so that
//! the statement becomes false. A mutation that still compiles means the theorem did not
//! carry the content it claims. Gated like the other real-Lean mutation tests. The module
//! imports nothing beyond Lean core, so the mutants compile with plain `lean`.
//!
//! Ported from `tests/test_pointed_initiality_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/WitnessedDifference/PointedInitiality.lean"],
    mutant_file: "PointedInitialityMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_d2_initial_claimed_for_s2",
            source: 0,
            old: "theorem d2_initial : Initial d2 := by\n",
            new: "theorem d2_initial : Initial s2 := by\n",
        },
        Mutation {
            label: "M2_s2_second_orientation_dropped",
            source: 0,
            old: "def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)\n",
            new: "def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = true)\n",
        },
        Mutation {
            label: "M3_s2_hom_direction_reversed",
            source: 0,
            old: "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by\n",
            new: "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom d2 s2) := by\n",
        },
        Mutation {
            label: "M4_third_point_case_includes_zero",
            source: 0,
            old: "theorem larger_not_initial (n : Nat) : ¬ Initial (wideObj (n + 1)) :=\n",
            new: "theorem larger_not_initial (n : Nat) : ¬ Initial (wideObj n) :=\n",
        },
        Mutation {
            label: "M5_wide_initial_iff_wrong_index",
            source: 0,
            old: "theorem wideObj_initial_iff (n : Nat) : Initial (wideObj n) ↔ n = 0 := by\n",
            new: "theorem wideObj_initial_iff (n : Nat) : Initial (wideObj n) ↔ n = 1 := by\n",
        },
        Mutation {
            label: "M6_initial_points_equal",
            source: 0,
            old: "theorem initial_a_ne_b {P : PtdRel} (hP : Initial P) : P.a ≠ P.b := by\n",
            new: "theorem initial_a_ne_b {P : PtdRel} (hP : Initial P) : P.a = P.b := by\n",
        },
        Mutation {
            label: "M11_s2_no_hom_to_loop",
            source: 0,
            old: "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by\n",
            new: "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 loop) := by\n",
        },
        Mutation {
            label: "M12_toBool_unique_constant_false",
            source: 0,
            old: "    g = k :=\n",
            new: "    g = fun _ => false :=\n",
        },
        Mutation {
            label: "M7_initial_edge_reversed",
            source: 0,
            old: "    P.r x y ↔ x = P.a ∧ y = P.b := by\n",
            new: "    P.r x y ↔ x = P.b ∧ y = P.a := by\n",
        },
        Mutation {
            label: "M8_wide_zero_equal_at_one",
            source: 0,
            old: "theorem wideObj_zero_morphisms_equal (T : PtdRel) (h k : Hom (wideObj 0) T) : h = k :=\n",
            new: "theorem wideObj_zero_morphisms_equal (T : PtdRel) (h k : Hom (wideObj 1) T) : h = k :=\n",
        },
        Mutation {
            label: "M9_swap_preserves_oriented",
            source: 0,
            old: "theorem swap_preserves_s2 : ∀ x y : Bool, S2 x y → S2 (!x) (!y) := by\n",
            new: "theorem swap_preserves_s2 : ∀ x y : Bool, D2 x y → D2 (!x) (!y) := by\n",
        },
        Mutation {
            label: "M10_swap_fixture_is_identity",
            source: 0,
            old: "theorem swap_not_hom_s2 : ¬ ∃ h : Hom s2 s2, h.f = Bool.not := by\n",
            new: "theorem swap_not_hom_s2 : ¬ ∃ h : Hom s2 s2, h.f = id := by\n",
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
