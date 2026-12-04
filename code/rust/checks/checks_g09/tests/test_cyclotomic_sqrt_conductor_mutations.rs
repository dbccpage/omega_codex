//! Statement mutations of `PhaseKernels.CyclotomicQuadraticSqrt` that must fail to compile.
//!
//! Each row weakens a term or falsifies a headline statement: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_drop_factor_four_in_quadConductor",
        "def quadConductor (d : Int) : Nat :=\n  if d = 1 then 1 else if d % 4 = 1 then d.natAbs else 4 * d.natAbs",
        "def quadConductor (d : Int) : Nat :=\n  if d = 1 then 1 else d.natAbs",
    ),
    (
        "M02_flip_sign_in_eighth_root_sqrt_neg_two",
        "theorem eighth_root_sqrt_neg_two {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)\n    {z8 : R} (hord : ExactOrder S 8 z8) :\n    S.mul (S.add z8 (pow S z8 3)) (S.add z8 (pow S z8 3)) = intMul S (-2) := by",
        "theorem eighth_root_sqrt_neg_two {R : Type} (S : Scalars R) (hz : NoZeroDivisors S)\n    {z8 : R} (hord : ExactOrder S 8 z8) :\n    S.mul (S.add z8 (pow S z8 3)) (S.add z8 (pow S z8 3)) = intMul S 2 := by",
    ),
    (
        "M03_weaken_conductor_dvd_to_absVal_dvd_in_cyclotomic_sqrt",
        "    (spec : SignedSquarefreeSpec) (hdvd : quadConductor spec.val ∣ n) :\n    S.mul (constructCyclotomicSqrt S n w spec) (constructCyclotomicSqrt S n w spec) =\n      intMul S spec.val := by",
        "    (spec : SignedSquarefreeSpec) (hdvd : spec.absVal ∣ n) :\n    S.mul (constructCyclotomicSqrt S n w spec) (constructCyclotomicSqrt S n w spec) =\n      intMul S spec.val := by",
    ),
    (
        "M04_drop_nonzero_denom_in_sqrt3_not_in_q_omega",
        "theorem sqrt3_not_in_q_omega (z : FiniteFieldGaussNormFixture.Eisenstein)\n    (c : Int) (hc : c ≠ 0) :\n    FiniteFieldGaussNormFixture.eMul z z ≠ ⟨3 * (c * c), 0⟩ := by",
        "theorem sqrt3_not_in_q_omega (z : FiniteFieldGaussNormFixture.Eisenstein)\n    (c : Int) :\n    FiniteFieldGaussNormFixture.eMul z z ≠ ⟨3 * (c * c), 0⟩ := by",
    ),
    (
        "M05_wrong_prime_in_first_missing_quadratic_prime_120",
        "theorem first_missing_quadratic_prime_120_eq_7 :\n    firstMissingQuadraticPrime 120 100 = some 7 := by",
        "theorem first_missing_quadratic_prime_120_eq_7 :\n    firstMissingQuadraticPrime 120 100 = some 5 := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/Math/PhaseKernels/CyclotomicQuadraticSqrt.lean",
            "CyclotomicQuadraticSqrtMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 5);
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
