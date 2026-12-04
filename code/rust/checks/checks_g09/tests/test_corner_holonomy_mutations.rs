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
        "M04_clockwise_loop_claimed_equal",
        "      mul cornerHol cornerHol' = one ∧ cornerHol' ≠ cornerHol := by decide",
        "      mul cornerHol cornerHol' = one ∧ cornerHol' = cornerHol := by decide",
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
    (
        "M08_clockwise_loop_claimed_counterclockwise_turn",
        "      cornerHol' = transpose (loop3 ex ez (neg ey)) ∧ cornerHol' = transpose cornerHol ∧",
        "      cornerHol' = loop3 ex ez (neg ey) ∧ cornerHol' = transpose cornerHol ∧",
    ),
    (
        "M09_face_stabiliser_without_the_half_turn",
        "def xTurns : List M3 := [one, qx, mul qx qx, mul qx (mul qx qx)]",
        "def xTurns : List M3 := [one, qx, mul qx (mul qx qx)]",
    ),
    (
        "M10_corner_turn_in_the_negative_sense",
        "    deficit 3 = 1 ∧ cornerHol = qx ∧ act cornerHol ey = ez ∧",
        "    deficit 3 = 1 ∧ cornerHol = qxInv ∧ act cornerHol ey = ez ∧",
    ),
    (
        "M11_hinge_product_reverses_an_axis",
        "      act (mul qx qz) ex ≠ neg ex ∧ act (mul qx qz) ey ≠ neg ey ∧",
        "      act (mul qx qz) ex = neg ex ∧ act (mul qx qz) ey ≠ neg ey ∧",
    ),
    (
        "M12_counterclockwise_corner_loop_claimed_inverse_turn",
        "      loop3 ex ez (neg ey) = qx ∧ loop3 ex (neg ez) ey = qx := by decide",
        "      loop3 ex ez (neg ey) = mul qx (mul qx qx) ∧ loop3 ex (neg ez) ey = qx := by decide",
    ),
    (
        "M13_cube_turns_with_a_repeated_entry",
        "⟨0, 0, -1, 0, -1, 0, -1, 0, 0⟩]",
        "⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩]",
    ),
    (
        "M14_clockwise_loop_claimed_positive_turn",
        "(orient a b c = -1 → loop3 a b c = transpose (quarter a))",
        "(orient a b c = -1 → loop3 a b c = quarter a)",
    ),
    (
        "M15_fold_crossed_back_claimed_the_same_turn",
        "foldTurn m n = transpose (foldTurn n m)",
        "foldTurn m n = foldTurn n m",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/CornerHolonomy.lean", "CornerHolonomyMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 15);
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
