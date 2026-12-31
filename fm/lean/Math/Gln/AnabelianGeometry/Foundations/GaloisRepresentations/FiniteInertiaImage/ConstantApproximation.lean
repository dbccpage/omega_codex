import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.PolynomialUnits

namespace PadicSections
namespace G
open Polynomial

variable {F : Type} [Field F] (O : ValuationSubring (RatFunc F))
  (hconst : ∀ a : F, algebraMap F (RatFunc F) a ∈ O) (c : F)
  (hc : O.valuation (RatFunc.X - algebraMap F (RatFunc F) c) < 1)

include hconst hc in
theorem exists_valuation_sub_algebraMap_const_lt_one (f : RatFunc F) (hf : f ∈ O) :
    ∃ a : F, O.valuation (f - algebraMap F (RatFunc F) a) < 1 := by
  set P := f.num
  set Q := f.denom
  have hQ0 : Q ≠ 0 := f.denom_ne_zero
  have hQm : algebraMap F[X] (RatFunc F) Q ≠ 0 := by
    intro h; exact hQ0 (IsFractionRing.injective F[X] (RatFunc F) (h.trans (map_zero _).symm))
  have hf' : f = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q :=
    (RatFunc.num_div_denom f).symm
  by_cases hQc : Q.eval c = 0
  · exfalso
    have hPc : P.eval c ≠ 0 := by
      intro hPc
      have h1 : (X - C c) ∣ P := dvd_iff_isRoot.2 hPc
      have h2 : (X - C c) ∣ Q := dvd_iff_isRoot.2 hQc
      exact Polynomial.not_isUnit_X_sub_C c ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' h1 h2)
    have hvP := valuation_polynomial_eq_one_of_eval_ne_zero O hconst c hc P hPc
    have hvQ := valuation_polynomial_lt_one_of_eval_eq_zero O hconst c hc Q hQc
    have hvf := (O.valuation_le_one_iff f).2 hf
    rw [hf', map_div₀, hvP] at hvf
    have hpos : 0 < O.valuation (algebraMap F[X] (RatFunc F) Q) :=
      (Valuation.pos_iff _).2 hQm
    rw [one_div, inv_le_one₀ hpos] at hvf
    exact absurd hvQ (not_lt.2 hvf)
  · refine ⟨P.eval c / Q.eval c, ?_⟩
    set N : F[X] := P * C (Q.eval c) - Q * C (P.eval c)
    have hN : N.eval c = 0 := by simp [N]; ring
    have hid : f - algebraMap F (RatFunc F) (P.eval c / Q.eval c) =
        algebraMap F[X] (RatFunc F) N /
          (algebraMap F[X] (RatFunc F) Q * algebraMap F (RatFunc F) (Q.eval c)) := by
      have hq : algebraMap F (RatFunc F) (Q.eval c) ≠ 0 := by
        rw [_root_.map_ne_zero]; exact hQc
      rw [hf']
      simp only [N, map_sub, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_div₀]
      field_simp
    rw [hid, map_div₀, map_mul, valuation_polynomial_eq_one_of_eval_ne_zero O hconst c hc Q hQc, valuation_ratFunc_const_eq_one_of_ne_zero O hconst _ hQc,
      mul_one, div_one]
    exact valuation_polynomial_lt_one_of_eval_eq_zero O hconst c hc N hN

end G
end PadicSections
