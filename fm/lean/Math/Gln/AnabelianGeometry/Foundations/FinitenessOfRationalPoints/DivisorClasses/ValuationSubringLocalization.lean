import Mathlib

namespace PadicSections
namespace B

theorem mem_valuationSubring_iff_exists_mul_eq {L : Type} [Field L] (V : ValuationSubring L) (B : Subring L) (M : Ideal B)
    (hM : M.IsMaximal)
    (hloc : ∀ x : L, (∃ b s : B, s ∉ M ∧ x * s = b) ∨ (∃ b s : B, s ∉ M ∧ x⁻¹ * s = b))
    (hB : ∀ b : B, (b : L) ∈ V) (hMV : ∀ m ∈ M, V.valuation (m : L) < 1) (x : L) :
    x ∈ V ↔ ∃ b s : B, s ∉ M ∧ x * s = b := by
  have hle : ∀ b : B, V.valuation (b : L) ≤ 1 := fun b => (V.valuation_le_one_iff _).2 (hB b)
  have hu : ∀ s : B, s ∉ M → V.valuation (s : L) = 1 := by
    intro s hs
    obtain ⟨y, i, hi, h⟩ := hM.exists_inv hs
    have h1 : ((y : L) * s + i) = 1 := by
      have := congrArg (fun z : B => (z : L)) h
      simpa using this
    by_contra hne
    have hlt : V.valuation (s : L) < 1 := lt_of_le_of_ne (hle s) hne
    have h2 : V.valuation ((y : L) * s + i) < 1 := by
      refine lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ?_ (hMV i hi))
      rw [map_mul]; exact (mul_le_of_le_one_left' (hle y)).trans_lt hlt
    rw [h1, map_one] at h2
    exact lt_irrefl _ h2
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact ⟨0, 1, fun h => hM.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp [hx0]⟩
    rcases hloc x with h | ⟨b, s, hs, h⟩
    · exact h
    · by_cases hb : b ∈ M
      · exfalso
        have h3 : V.valuation x⁻¹ * V.valuation (s : L) = V.valuation (b : L) := by
          rw [← map_mul, h]
        rw [hu s hs, mul_one] at h3
        have h4 : V.valuation (x * x⁻¹) < 1 := by
          rw [map_mul, h3]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hx)).trans_lt (hMV b hb)
        rw [mul_inv_cancel₀ hx0, map_one] at h4
        exact lt_irrefl _ h4
      · refine ⟨s, b, hb, ?_⟩
        rw [← h, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  · rintro ⟨b, s, hs, h⟩
    rw [← V.valuation_le_one_iff]
    have h3 : V.valuation x * V.valuation (s : L) = V.valuation (b : L) := by
      rw [← map_mul, h]
    rw [hu s hs, mul_one] at h3
    rw [h3]; exact hle b

theorem valuationSubring_eq_of_dominates {L : Type} [Field L] (V W : ValuationSubring L) (B : Subring L) (M : Ideal B)
    (hM : M.IsMaximal)
    (hloc : ∀ x : L, (∃ b s : B, s ∉ M ∧ x * s = b) ∨ (∃ b s : B, s ∉ M ∧ x⁻¹ * s = b))
    (hBV : ∀ b : B, (b : L) ∈ V) (hMV : ∀ m ∈ M, V.valuation (m : L) < 1)
    (hBW : ∀ b : B, (b : L) ∈ W) (hMW : ∀ m ∈ M, W.valuation (m : L) < 1) : V = W := by
  ext x
  rw [mem_valuationSubring_iff_exists_mul_eq V B M hM hloc hBV hMV, mem_valuationSubring_iff_exists_mul_eq W B M hM hloc hBW hMW]

end B
end PadicSections
