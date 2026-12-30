import Mathlib

namespace PadicSections
namespace O

variable {F : Type*} [Field F]

theorem valuation_lt_one_iff_inv_not_mem₁₁ (A : ValuationSubring F) {z : F} (hz : z ≠ 0) :
    A.valuation z < 1 ↔ z⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀, not_le]
  exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))).symm

theorem valuation_lt_one_of_le_valuationSubring {W V : ValuationSubring F} (hWV : W ≤ V) {z : F}
    (hz : V.valuation z < 1) : W.valuation z < 1 := by
  by_cases h0 : z = 0
  · subst h0; simp
  rw [valuation_lt_one_iff_inv_not_mem₁₁ _ h0] at hz ⊢
  exact fun h => hz (hWV h)

theorem lt_of_agree {W V : ValuationSubring F} {L : Subfield F}
    (hag : ∀ e ∈ L, e ∈ W ↔ e ∈ V) {e : F} (he : e ∈ L) (hz : W.valuation e < 1) :
    V.valuation e < 1 := by
  by_cases h0 : e = 0
  · subst h0; simp
  rw [valuation_lt_one_iff_inv_not_mem₁₁ _ h0] at hz ⊢
  exact fun h => hz ((hag _ (inv_mem he)).2 h)

end O
end PadicSections
