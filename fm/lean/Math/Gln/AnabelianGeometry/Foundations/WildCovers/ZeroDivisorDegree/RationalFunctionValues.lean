import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosAndSubfield

namespace PadicSections
namespace Y
open PadicSections.B Polynomial

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ratFunc_valuation_eq_zpow_at_zeros {x : F} (hx0 : x ≠ 0) {a : F} (ha : a ∈ IntermediateField.adjoin K ({x} : Set F))
    (ha0 : a ≠ 0) : ∃ (n : ℤ) (c : K), ∀ W : HPlace K F, W.1.valuation x < 1 →
      W.1.valuation a = W.1.valuation x ^ n ∧
      W.1.valuation (a * x ^ (-n) - algebraMap K F c) < 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) a).1 ha
  have hs0 : aeval x s ≠ 0 := fun h => ha0 (by rw [h, div_zero])
  have hr0 : r ≠ 0 := fun h => ha0 (by rw [h, map_zero, zero_div])
  have hs : s ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  obtain ⟨i, r', hr', rfl⟩ := PadicSections.O.exists_eq_X_pow_mul_coeff_zero_ne r hr0
  obtain ⟨j, s', hs', rfl⟩ := PadicSections.O.exists_eq_X_pow_mul_coeff_zero_ne s hs
  have hS : aeval x s' ≠ 0 := fun h => hs0 (by rw [map_mul, h, mul_zero])
  refine ⟨(i : ℤ) - j, r'.coeff 0 / s'.coeff 0, fun W hW => ?_⟩
  have hr1 := PadicSections.O.valuation_aeval_eq_one_of_coeff_zero_ne₄ W hW r' hr'
  have hs1 := PadicSections.O.valuation_aeval_eq_one_of_coeff_zero_ne₄ W hW s' hs'
  have hv0 : W.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have e1 : aeval x (X ^ i * r') / aeval x (X ^ j * s') * x ^ (-((i : ℤ) - j)) =
      aeval x r' / aeval x s' := by
    rw [neg_sub, zpow_sub₀ hx0, zpow_natCast, zpow_natCast]
    simp only [map_mul, map_pow, aeval_X]
    field_simp
  constructor
  · simp only [map_div₀, map_mul, map_pow, aeval_X, hr1, hs1, mul_one]
    rw [zpow_sub₀ hv0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  · rw [e1]
    set c := r'.coeff 0 / s'.coeff 0 with hc
    have e2 : aeval x r' / aeval x s' - algebraMap K F c = aeval x (r' - C c * s') / aeval x s' := by
      rw [map_sub, map_mul, aeval_C, sub_div, mul_div_assoc, div_self hS, mul_one]
    have hcoef : (r' - C c * s').coeff 0 = 0 := by
      rw [coeff_sub, coeff_C_mul, hc, div_mul_cancel₀ _ hs', sub_self]
    have e3 : aeval x (r' - C c * s') = x * aeval x (divX (r' - C c * s')) := by
      conv_lhs => rw [← X_mul_divX_add (r' - C c * s'), hcoef]
      rw [map_add, map_mul, aeval_X, aeval_C, map_zero, add_zero]
    have hxW : x ∈ W.1 := (W.1.valuation_le_one_iff x).1 hW.le
    have h4 := (W.1.valuation_le_one_iff _).2 (PadicSections.O.aeval_mem_place₈ W hxW (divX (r' - C c * s')))
    rw [e2, e3, map_div₀, hs1, div_one, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4) hW

end
end Y
end PadicSections
