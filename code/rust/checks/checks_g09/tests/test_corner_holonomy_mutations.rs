//! Statement mutations of `WitnessedDifference.CornerHolonomy` (DER-11301) that must fail to
//! compile.
//!
//! Each row makes a definition or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_corner_turn_reversed",
        "      act cornerHol ez = neg ey ∧ cornerHol ≠ one",
        "      act cornerHol ez = ey ∧ cornerHol ≠ one",
    ),
    (
        "M02_fold_crossed_twice_the_same_way",
        "theorem fold_holonomy_trivial : mul qzInv qz = one",
        "theorem fold_holonomy_trivial : mul qz qz = one",
    ),
    (
        "M03_hinges_commute",
        "    mul qz qx ≠ mul qx qz ∧",
        "    mul qz qx = mul qx qz ∧",
    ),
    (
        "M04_corner_commutes_with_a_hinge_off_its_axis",
        "      mul cornerHol cornerHol' = mul cornerHol' cornerHol := by decide",
        "      mul cornerHol qz = mul qz cornerHol := by decide",
    ),
    (
        "M05_turn_count_off_by_one_face",
        "    8 * deficit 3 = 4 * ((8 : Int) - 12 + 6) ∧",
        "    8 * deficit 3 = 4 * ((8 : Int) - 12 + 7) ∧",
    ),
    (
        "M06_two_hinge_loop_about_the_wrong_diagonal",
        "act (mul qx qz) ⟨1, -1, 1⟩ = ⟨1, -1, 1⟩",
        "act (mul qx qz) ⟨1, 1, 1⟩ = ⟨1, 1, 1⟩",
    ),
    (
        "M07_fold_turn_about_y_reversed",
        "def qy : M3 := ⟨0, 0, 1, 0, 1, 0, -1, 0, 0⟩",
        "def qy : M3 := ⟨0, 0, -1, 0, 1, 0, 1, 0, 0⟩",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/WitnessedDifference/CornerHolonomy.lean", "CornerHolonomyMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 7);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
