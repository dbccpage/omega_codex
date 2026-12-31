import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.LowDegreeValuation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F] [Finite F]

theorem valuation_poly_sub_leading_term_lt (A : ValuationSubring (RatFunc F)) (hX : 1 < A.valuation RatFunc.X)
    (P : F[X]) :
    A.valuation (algebraMap F[X] (RatFunc F) P -
      RatFunc.C P.leadingCoeff * RatFunc.X ^ P.natDegree) < A.valuation RatFunc.X ^ P.natDegree := by
  have hpos : (0 : _) < A.valuation RatFunc.X := lt_trans zero_lt_one hX
  have e : algebraMap F[X] (RatFunc F) P - RatFunc.C P.leadingCoeff * RatFunc.X ^ P.natDegree =
      algebraMap F[X] (RatFunc F) P.eraseLead := by
    rw [← self_sub_monomial_natDegree_leadingCoeff, map_sub, ← C_mul_X_pow_eq_monomial, map_mul,
      map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [e]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
  · exact valuation_poly_lt_X_pow_of_natDegree_lt A hX _ _ h
  · rw [h, map_zero, map_zero]; exact pow_pos hpos _

theorem valuation_poly_eq_X_pow_natDegree_of_one_lt (A : ValuationSubring (RatFunc F)) (hX : 1 < A.valuation RatFunc.X)
    (P : F[X]) (hP : P ≠ 0) :
    A.valuation (algebraMap F[X] (RatFunc F) P) = A.valuation RatFunc.X ^ P.natDegree := by
  have h1 : A.valuation (RatFunc.C P.leadingCoeff * RatFunc.X ^ P.natDegree) =
      A.valuation RatFunc.X ^ P.natDegree := by
    rw [map_mul, map_pow, valuation_ratFunc_C_eq_one A _ (leadingCoeff_ne_zero.2 hP), one_mul]
  have h2 := valuation_poly_sub_leading_term_lt A hX P
  rw [← h1] at h2 ⊢
  exact Valuation.map_eq_of_sub_lt _ h2

end G
end PadicSections
