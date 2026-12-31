import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.InertiaGroups

namespace PadicSections
namespace G
open Polynomial

variable {F : Type} [Field F] (O : ValuationSubring (RatFunc F))
  (hconst : ∀ a : F, algebraMap F (RatFunc F) a ∈ O) (c : F)
  (hc : O.valuation (RatFunc.X - algebraMap F (RatFunc F) c) < 1)

include hconst hc in
theorem algebraMap_polynomial_mem_valuationSubring (R : F[X]) : algebraMap F[X] (RatFunc F) R ∈ O := by
  have hX : (RatFunc.X : RatFunc F) ∈ O := by
    have h1 : RatFunc.X - algebraMap F (RatFunc F) c ∈ O := (O.valuation_le_one_iff _).1 hc.le
    have := add_mem h1 (hconst c)
    simpa using this
  induction R using Polynomial.induction_on with
  | C a => rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact hconst a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
    exact mul_mem h hX

include hconst hc in
theorem valuation_polynomial_lt_one_of_eval_eq_zero (R : F[X]) (hR : R.eval c = 0) :
    O.valuation (algebraMap F[X] (RatFunc F) R) < 1 := by
  have hdiv : R = (X - C c) * (R /ₘ (X - C c)) :=
    ((mul_divByMonic_eq_iff_isRoot).2 hR).symm
  rw [hdiv, map_mul, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C]
  calc O.valuation (RatFunc.X - algebraMap F (RatFunc F) c) *
        O.valuation (algebraMap F[X] (RatFunc F) (R /ₘ (X - C c)))
      ≤ O.valuation (RatFunc.X - algebraMap F (RatFunc F) c) * 1 := by
        gcongr; exact (O.valuation_le_one_iff _).2 (algebraMap_polynomial_mem_valuationSubring O hconst c hc _)
    _ < 1 := by rw [mul_one]; exact hc

include hconst in
theorem valuation_ratFunc_const_eq_one_of_ne_zero (a : F) (ha : a ≠ 0) : O.valuation (algebraMap F (RatFunc F) a) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hconst a)
  have h2 := (O.valuation_le_one_iff _).2 (hconst a⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < O.valuation (algebraMap F (RatFunc F) a) :=
    (Valuation.pos_iff _).2 (by simpa using ha)
  rw [inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

include hconst hc in
theorem valuation_polynomial_eq_one_of_eval_ne_zero (R : F[X]) (hR : R.eval c ≠ 0) :
    O.valuation (algebraMap F[X] (RatFunc F) R) = 1 := by
  have hs : R = (R - C (R.eval c)) + C (R.eval c) := by ring
  have h1 := valuation_polynomial_lt_one_of_eval_eq_zero O hconst c hc (R - C (R.eval c)) (by simp)
  have h2 : O.valuation (algebraMap F[X] (RatFunc F) (C (R.eval c))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact valuation_ratFunc_const_eq_one_of_ne_zero O hconst _ hR
  rw [hs, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [h2]; exact h1), h2]

end G
end PadicSections
