import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveResiduesStatements

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample

noncomputable section

open Polynomial

variable {K : Type} [Field K] [CharZero K]

theorem disc_not_sq (y : MvPolynomial (Fin 3) K) :
    y ^ 2 ≠ MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 0 * MvPolynomial.X 2 := by
  intro h
  have h2 := congrArg (MvPolynomial.aeval (R := K) (![X, 0, 1] : Fin 3 → K[X])) h
  simp only [map_pow, map_sub, map_mul, MvPolynomial.aeval_X, map_ofNat] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_sub] at h2
  have h3 := congrArg natDegree h2
  rw [natDegree_pow, natDegree_neg, show (4 : K[X]) * X = C 4 * X by rw [map_ofNat C 4],
    natDegree_C_mul_X _ (by norm_num)] at h3
  omega

theorem generic_quadratic_no_root_fractionRing (f : FractionRing (MvPolynomial (Fin 3) K)) :
    algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) (MvPolynomial.X 0) +
      algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K))
        (MvPolynomial.X 1) * f +
      algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K))
        (MvPolynomial.X 2) * f ^ 2 ≠ 0 := by
  intro h
  set A := algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K))
  set g := 2 * A (MvPolynomial.X 2) * f + A (MvPolynomial.X 1)
  have hg : g ^ 2 = A (MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 0 * MvPolynomial.X 2) := by
    simp only [g, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (4 * A (MvPolynomial.X 2)) * h
  have hint : IsIntegral (MvPolynomial (Fin 3) K) g := by
    refine ⟨X ^ 2 - C (MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 0 * MvPolynomial.X 2),
      monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    rw [hg]
    exact sub_self _
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine disc_not_sq y (IsFractionRing.injective (MvPolynomial (Fin 3) K)
    (FractionRing (MvPolynomial (Fin 3) K)) ?_)
  rw [map_pow, hy, hg]

end

end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
