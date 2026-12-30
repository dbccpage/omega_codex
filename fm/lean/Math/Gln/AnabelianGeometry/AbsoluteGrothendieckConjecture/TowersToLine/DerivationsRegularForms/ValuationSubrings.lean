import Mathlib

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
noncomputable section

theorem valuation_lt_one_iff_mem_and_inv_notMem₃ {K : Type} [Field K] (A : ValuationSubring K) (a : K) :
    A.valuation a < 1 ↔ a ∈ A ∧ (a ≠ 0 → a⁻¹ ∉ A) := by
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff a).1 h.le, fun ha hinv => ?_⟩
    have h1 := (A.valuation_le_one_iff a⁻¹).2 hinv
    have h2 : A.valuation a * A.valuation a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have h3 : A.valuation a * A.valuation a⁻¹ < 1 := (mul_le_of_le_one_right' h1).trans_lt h
    rw [h2] at h3
    exact lt_irrefl _ h3
  · rintro ⟨ha, hinv⟩
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0, map_zero]
      exact zero_lt_one
    · refine lt_of_le_of_ne ((A.valuation_le_one_iff a).2 ha) fun h1 => hinv h0 ?_
      rw [← A.valuation_le_one_iff, map_inv₀, h1, inv_one]

theorem valuation_comap_lt_one_iff₆ {K L : Type} [Field K] [Field L] (e : K →+* L) (O : ValuationSubring L) (a : K) :
    (O.comap e).valuation a < 1 ↔ O.valuation (e a) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₃, valuation_lt_one_iff_mem_and_inv_notMem₃, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    Ne, Ne, map_eq_zero_iff e e.injective]

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
