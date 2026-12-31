import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.PolynomialValuation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F] [Finite F]

theorem exists_valuation_sub_C_lt_one_of_one_lt_X (A : ValuationSubring (RatFunc F)) (hX : 1 < A.valuation RatFunc.X)
    (f : RatFunc F) (hf : f ∈ A) : ∃ c : F, A.valuation (f - RatFunc.C c) < 1 := by
  have hpos : (0 : _) < A.valuation RatFunc.X := lt_trans zero_lt_one hX
  set N := f.num
  set D := f.denom
  have hD : D ≠ 0 := f.denom_ne_zero
  by_cases hN : N = 0
  · refine ⟨0, ?_⟩
    have : f = 0 := by
      rw [← f.num_div_denom]; show algebraMap _ _ N / _ = _; rw [hN, map_zero, zero_div]
    rw [this, map_zero, sub_zero, map_zero]; exact zero_lt_one
  set N' := algebraMap F[X] (RatFunc F) N
  set D' := algebraMap F[X] (RatFunc F) D
  have hD' : D' ≠ 0 := by
    simpa [D'] using hD
  have hf' : f = N' / D' := f.num_div_denom.symm
  have vN := valuation_poly_eq_X_pow_natDegree_of_one_lt A hX N hN
  have vD := valuation_poly_eq_X_pow_natDegree_of_one_lt A hX D hD
  have hvD0 : A.valuation D' ≠ 0 := by rw [vD]; exact pow_ne_zero _ hpos.ne'
  have hle : N.natDegree ≤ D.natDegree := by
    have h1 : A.valuation f ≤ 1 := (A.valuation_le_one_iff f).2 hf
    rw [hf', map_div₀, vN, vD] at h1
    have h2 := (div_le_one₀ (pow_pos hpos _)).1 h1
    exact (pow_le_pow_iff_right₀ hX).1 h2
  rcases lt_or_eq_of_le hle with hlt | heq
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, hf', map_div₀, vN, vD]
    exact (div_lt_one₀ (pow_pos hpos _)).2 (pow_lt_pow_right₀ hX hlt)
  · set a := N.leadingCoeff
    set b := D.leadingCoeff
    have hb : b ≠ 0 := leadingCoeff_ne_zero.2 hD
    refine ⟨a / b, ?_⟩
    have e : f - RatFunc.C (a / b) =
        (RatFunc.C b * (N' - RatFunc.C a * RatFunc.X ^ N.natDegree) -
          RatFunc.C a * (D' - RatFunc.C b * RatFunc.X ^ D.natDegree)) / (RatFunc.C b * D') := by
      have hCb : (RatFunc.C b : RatFunc F) ≠ 0 := by simpa using hb
      rw [hf', heq, map_div₀]
      field_simp
      ring
    rw [e, map_div₀, map_mul, valuation_ratFunc_C_eq_one A b hb, one_mul, vD]
    apply (div_lt_one₀ (pow_pos hpos _)).2
    apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
    apply max_lt
    · rw [map_mul, valuation_ratFunc_C_eq_one A b hb, one_mul, ← heq]
      exact valuation_poly_sub_leading_term_lt A hX N
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valuation_ratFunc_C_le_one A a))
        (valuation_poly_sub_leading_term_lt A hX D)

end G
end PadicSections
