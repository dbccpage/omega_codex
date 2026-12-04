//! Statement mutations of `PhaseKernels.PrimeGaussSignLaw` that must fail to compile.
//!
//! Each row weakens a term or falsifies a headline statement: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_flip_sign_in_prime_gauss_sum_sq",
        "    S.mul (gaussSum S p z) (gaussSum S p z) =\n      if p % 4 = 1 then sumTo S (fun _ => S.one) p\n      else S.neg (sumTo S (fun _ => S.one) p) := by",
        "    S.mul (gaussSum S p z) (gaussSum S p z) =\n      if p % 4 = 1 then S.neg (sumTo S (fun _ => S.one) p)\n      else sumTo S (fun _ => S.one) p := by",
    ),
    (
        "M02_drop_mod4_eq_one_in_sq_mod4_eq_one",
        "    (h2 : ¬ (p : Int) ∣ 2) (h1 : p % 4 = 1) :\n    S.mul (gaussSum S p z) (gaussSum S p z) = sumTo S (fun _ => S.one) p := by",
        "    (h2 : ¬ (p : Int) ∣ 2) :\n    S.mul (gaussSum S p z) (gaussSum S p z) = sumTo S (fun _ => S.one) p := by",
    ),
    (
        "M03_drop_mod4_eq_three_in_sq_mod4_eq_three",
        "    (h2 : ¬ (p : Int) ∣ 2) (h3 : p % 4 = 3) :\n    S.mul (gaussSum S p z) (gaussSum S p z) = S.neg (sumTo S (fun _ => S.one) p) := by",
        "    (h2 : ¬ (p : Int) ∣ 2) :\n    S.mul (gaussSum S p z) (gaussSum S p z) = S.neg (sumTo S (fun _ => S.one) p) := by",
    ),
    (
        "M04_drop_two_p_nonzero_in_real_iff",
        "    (h2p : S.add (sumTo S (fun _ => S.one) p) (sumTo S (fun _ => S.one) p) ≠ S.zero) :\n    gaussSumPartner S p z = gaussSum S p z ↔ p % 4 = 1 := by",
        "    :\n    gaussSumPartner S p z = gaussSum S p z ↔ p % 4 = 1 := by",
    ),
    (
        "M05_wrong_sign_in_g3_eisenstein_fixture",
        "      FiniteFieldGaussNormFixture.eisensteinStar.neg\n        (sumTo FiniteFieldGaussNormFixture.eisensteinStar.toScalars\n          (fun _ => FiniteFieldGaussNormFixture.eisensteinStar.one) 3) := by",
        "      sumTo FiniteFieldGaussNormFixture.eisensteinStar.toScalars\n        (fun _ => FiniteFieldGaussNormFixture.eisensteinStar.one) 3 := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/Math/PhaseKernels/PrimeGaussSignLaw.lean",
            "PrimeGaussSignLawMutant.lean",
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
