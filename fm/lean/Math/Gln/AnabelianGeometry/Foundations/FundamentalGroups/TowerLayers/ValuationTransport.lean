import Mathlib

namespace PadicSections
namespace G

theorem valuation_eq_one_iff_mem_inv_mem {K : Type} [Field K] (W : ValuationSubring K) (x : K) :
    W.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ W ∧ x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h
    refine ⟨?_, h.le, by rw [h, inv_one]⟩
    rintro rfl
    simp at h
  · rintro ⟨h0, h1, h2⟩
    have hv : W.valuation x ≠ 0 := by simpa using h0
    refine le_antisymm h1 ?_
    by_contra hlt
    rw [not_le] at hlt
    have : 1 < (W.valuation x)⁻¹ := one_lt_inv₀ ( zero_lt_iff.mpr hv) |>.mpr hlt
    exact absurd h2 (not_le.mpr this)

theorem valuation_eq_one_lt_one_iff_of_ringEquiv {K : Type} [Field K] (W W' : ValuationSubring K) (e : K ≃+* K)
    (he : ∀ x, x ∈ W' ↔ e x ∈ W) (x : K) :
    (W'.valuation x = 1 ↔ W.valuation (e x) = 1) ∧
      (W'.valuation x < 1 ↔ W.valuation (e x) < 1) := by
  have h1 : W'.valuation x = 1 ↔ W.valuation (e x) = 1 := by
    rw [valuation_eq_one_iff_mem_inv_mem, valuation_eq_one_iff_mem_inv_mem, he, he, map_inv₀]
    simp
  refine ⟨h1, ?_⟩
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, W'.valuation_le_one_iff, W.valuation_le_one_iff, he, ne_eq, ne_eq, h1]

end G
end PadicSections
