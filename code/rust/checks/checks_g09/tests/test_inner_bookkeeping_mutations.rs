//! Statement mutations of `WitnessedDifference.InnerBookkeeping` (`DER-12307`)
//! that must fail to compile.

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_single_m_claims_isotropic",
        "theorem single_M_classification (A B C : Rat) :\n    CovariantTwo (qForm A B C) M ↔ C = A - 2 * B := by",
        "theorem single_M_classification (A B C : Rat) :\n    CovariantTwo (qForm A B C) M ↔ Isotropic A B C := by",
    ),
    (
        "M02_single_mprime_weakened_to_diagonal_equality",
        "theorem single_Mprime_classification (A B C : Rat) :\n    CovariantTwo (qForm A B C) Mprime ↔ Isotropic A B C := by",
        "theorem single_Mprime_classification (A B C : Rat) :\n    CovariantTwo (qForm A B C) Mprime ↔ A = C := by",
    ),
    (
        "M03_qstar_mprime_defect_claimed_zero",
        "    qStar (1, 1) = 6 ∧ qStar (Mprime (1, 1)) - 2 * qStar (1, 1) = -8 := by",
        "    qStar (1, 1) = 6 ∧ qStar (Mprime (1, 1)) - 2 * qStar (1, 1) = 0 := by",
    ),
    (
        "M04_intrinsic_split_wrong_eigenvalue",
        "      (c = 2 ∧ ∃ w : Rat, 0 < w ∧ ∀ m n : Int, q (m, n) = w * Q.ofInt (m * m + n * n)) := by",
        "      (c = 3 ∧ ∃ w : Rat, 0 < w ∧ ∀ m n : Int, q (m, n) = w * Q.ofInt (m * m + n * n)) := by",
    ),
    (
        "M05_output_label_claims_isotropic",
        "theorem output_label_classification (A B C : Rat) :\n    (∀ z : G, qForm A B C (M z) = qForm A B C (Mprime z)) ↔ A = C := by",
        "theorem output_label_classification (A B C : Rat) :\n    (∀ z : G, qForm A B C (M z) = qForm A B C (Mprime z)) ↔ Isotropic A B C := by",
    ),
    (
        "M06_mod3_claimed_parallelogram_at_one_two",
        "    qMod3 (ga (1, 0) (2, 0)) + qMod3 (gs (1, 0) (2, 0)) = 11 ∧",
        "    qMod3 (ga (1, 0) (2, 0)) + qMod3 (gs (1, 0) (2, 0)) = 20 ∧",
    ),
    (
        "M07_quarter_turn_drops_quarter_turn_hypothesis",
        "theorem quarter_turn_selects_isotropic_on_G2 (R : Readout) (c : Scale) (hc : posScale c) :\n    (OK R ∧ Mix R c ∧ Swap R ∧ Par R ∧ QuarterTurnG2 R) ↔\n    IsotropicNormG2 R c := by",
        "theorem quarter_turn_selects_isotropic_on_G2 (R : Readout) (c : Scale) (hc : posScale c) :\n    (OK R ∧ Mix R c ∧ Swap R ∧ Par R) ↔\n    IsotropicNormG2 R c := by",
    ),
    (
        "M08_outer_mix_inner_split_claimed_isotropic",
        "    R ((1, 0), zg) = 1 ∧ R ((0, 1), zg) = 2 ∧ ¬ IsotropicNormG2 R (some 2) := by",
        "    R ((1, 0), zg) = 1 ∧ R ((0, 1), zg) = 2 ∧ IsotropicNormG2 R (some 2) := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/Math/WitnessedDifference/InnerBookkeeping.lean",
            "InnerBookkeepingMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 8);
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
