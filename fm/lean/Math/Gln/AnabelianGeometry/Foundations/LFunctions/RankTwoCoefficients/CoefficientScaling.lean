import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.Part01

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def completeHomogDivisorProd {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (yx : B.HPlace ka K → R) (E : B.HDiv ka K) : R :=
  ∏ x ∈ E.support, hR (yx x) 1 (E x).toNat

theorem deg_eq_sum_support_of_nonneg {ka K : Type} [Field ka] [Field K] [Algebra ka K] (E : B.HDiv ka K)
    (hE : 0 ≤ E) : E.deg = ((∑ x ∈ E.support, x.deg * (E x).toNat : ℕ) : ℤ) := by
  unfold B.HDiv.deg Finsupp.sum
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Int.toNat_of_nonneg (hE x)]
  ring

theorem laW_eq_pow_mul_completeHomogDivisorProd {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (sq : R) (hsq : sq ^ 2 = (Nat.card ka : R)) (yx : B.HPlace ka K → R) (E : B.HDiv ka K)
    (hE : 0 ≤ E) : laW sq yx E = sq ^ E.deg.toNat * completeHomogDivisorProd yx E := by
  rw [laW, if_pos hE, deg_eq_sum_support_of_nonneg E hE, Int.toNat_natCast, completeHomogDivisorProd, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  have hq : ((Nat.card ka ^ x.deg : ℕ) : R) = (sq ^ x.deg) ^ 2 * 1 := by
    push_cast
    rw [← hsq]
    ring
  rw [hq, rankTwoCoeff_recursion_scale, pow_mul]

theorem cf_laW_eq_pow_mul_cf {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [Field R]
    (sq : R) (hsq : sq ^ 2 = (Nat.card ka : R)) (yx : B.HPlace ka K → R)
    (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ) (f : Finset (B.HPlace ka K)) (j : ℤ) :
    cf pi (laW sq yx) ch f j = sq ^ j.toNat * cf pi (completeHomogDivisorProd yx) ch f j := by
  unfold cf
  rw [mul_finsum]
  apply finsum_congr
  intro E
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs with hE
  · rw [laW_eq_pow_mul_completeHomogDivisorProd sq hsq yx E hE.1, hE.2.1]
    ring
  · ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
