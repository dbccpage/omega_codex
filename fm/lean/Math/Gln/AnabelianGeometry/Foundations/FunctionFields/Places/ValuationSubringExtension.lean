import Mathlib

namespace PadicSections
namespace H

theorem exists_valuationSubring_comap_eq₁₅ {F F' : Type} [Field F] [Field F'] (j : F →+* F') (O : ValuationSubring F) :
    ∃ B : ValuationSubring F', B.comap j = O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map j).exists_le_valuationSubring
  refine ⟨B, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxO
    have hx0 : x ≠ 0 := by rintro rfl; exact hxO O.zero_mem
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
    let y : (O.toLocalSubring.map j).toSubring := ⟨j x⁻¹, Subring.mem_map.2 ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨j x, hx⟩, Subtype.ext ?_⟩
      show j x⁻¹ * j x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hu)
    obtain ⟨w, hw, hwz⟩ := Subring.mem_map.1 z.2
    have h1 : j x⁻¹ * j w = 1 := by
      have := congrArg Subtype.val hz
      rw [hwz]
      exact this
    rw [← map_mul, ← map_one j] at h1
    have h2 := j.injective h1
    have : w = x := by
      field_simp at h2
      exact h2
    exact hxO (this ▸ hw)
  · intro x hx
    exact hle (Subring.mem_map.2 ⟨x, hx, rfl⟩)

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₂ {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · have h0 : A.valuation x ≠ 0 := by simpa using hx
    simp only [hx, false_or]
    rw [← A.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀]
    exact ⟨fun h => ⟨zero_lt_iff.2 h0, h⟩, fun h => h.2⟩

theorem comap_ringHom_valuation_le_one_iff {F F' : Type} [Field F] [Field F'] (j : F →+* F')
    (B : ValuationSubring F') (x : F) :
    (B.comap j).valuation x ≤ 1 ↔ B.valuation (j x) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]
  rfl

theorem comap_ringHom_valuation_lt_one_iff {F F' : Type} [Field F] [Field F'] (j : F →+* F')
    (B : ValuationSubring F') (x : F) :
    (B.comap j).valuation x < 1 ↔ B.valuation (j x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₂, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₂, map_eq_zero, ← map_inv₀]
  rfl

end H
end PadicSections
