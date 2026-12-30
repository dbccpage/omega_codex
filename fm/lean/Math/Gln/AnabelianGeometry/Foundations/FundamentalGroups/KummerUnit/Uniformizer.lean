import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.LocalDefs

noncomputable section

namespace PadicSections
namespace G

open B

theorem uniformizerNeZero_holds : UniformizerNeZero := by
  intro K F _ _ _ V t ht h0
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ V.1 := by
    by_contra h
    push_neg at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have hi : x⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem x).resolve_left hx
  have hle : V.1.valuation x⁻¹ ≤ 1 := (V.1.valuation_le_one_iff _).2 hi
  have hne : V.1.valuation x⁻¹ ≠ 1 := by
    intro h1
    apply hx
    rw [← V.1.valuation_le_one_iff]
    have : V.1.valuation x = 1 := by
      rw [map_inv₀] at h1
      exact inv_eq_one.1 h1
    rw [this]
  have hlt : V.1.valuation x⁻¹ < 1 := lt_of_le_of_ne hle hne
  have h2 := ht.2 _ hlt
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h2
  exact hx0 (inv_eq_zero.1 h2)

end G
end PadicSections

end
