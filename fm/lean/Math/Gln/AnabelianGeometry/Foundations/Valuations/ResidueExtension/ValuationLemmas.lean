import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₃ {F : Type} [Field F] (A : ValuationSubring F) (y : F) :
    A.valuation y < 1 ↔ (y = 0 ∨ y⁻¹ ∉ A) := by
  by_cases hy : y = 0
  · simp [hy]
  · have h0 : 0 < A.valuation y := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, ← not_lt]
    simp [hy]

theorem comap_valuation_lt_one_iff₈ {K T : Type} [Field K] [Field T] (f : K →+* T) (V : ValuationSubring T)
    (x : K) : (V.comap f).valuation x < 1 ↔ V.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₃, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₃, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero_iff f f.injective]

theorem valuation_algEquiv_lt_one_of_stable {R F : Type} [CommRing R] [Field F] [Algebra R F] (A : ValuationSubring F)
    (σ : F ≃ₐ[R] F) (hσ : ∀ a, σ a ∈ A ↔ a ∈ A) (x : F) (hx : A.valuation x < 1) :
    A.valuation (σ x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₃] at hx ⊢
  rcases hx with h | h
  · left; rw [h, map_zero]
  · right; rw [← map_inv₀, hσ]; exact h

end G
end PadicSections
