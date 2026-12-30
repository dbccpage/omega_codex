import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_valuationSubring_comap_eq₆ {F E : Type} [Field F] [Field E] (φ : F →+* E) (P : ValuationSubring F) :
    ∃ Q : ValuationSubring E, Q.comap φ = P := by
  obtain ⟨V, hV⟩ := (LocalSubring.map φ P.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have himg : ∀ x ∈ P, φ x ∈ V := fun x hx => hle ⟨x, hx, rfl⟩
  refine ⟨V, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_, himg x⟩
  by_contra hxQ
  have hx0 : x ≠ 0 := fun h => hxQ (h ▸ P.zero_mem)
  have hinv : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxQ
  let y : (LocalSubring.map φ P.toLocalSubring).toSubring := ⟨φ x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨φ x, hx⟩, Subtype.ext ?_⟩
    change φ x⁻¹ * φ x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have hu' : IsUnit y := hloc.map_nonunit y hu
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu'
  obtain ⟨w, hw, hwz⟩ := z.2
  have h1 : φ x⁻¹ * φ w = 1 := by
    have := congrArg Subtype.val hz
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [hwz]; exact this
  rw [← map_mul, ← map_one φ] at h1
  have h2 := φ.injective h1
  have : w = x := by field_simp at h2; exact h2
  exact hxQ (this ▸ hw)

theorem valuation_map_lt_one_iff_of_comap_eq₃ {F E : Type} [Field F] [Field E] (φ : F →+* E) {P : ValuationSubring F}
    {Q : ValuationSubring E} (h : Q.comap φ = P) (x : F) :
    Q.valuation (φ x) < 1 ↔ P.valuation x < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← h,
    ← map_inv₀, map_eq_zero_iff φ φ.injective]
  rfl

theorem map_mem_iff_of_comap_eq {F E : Type} [Field F] [Field E] (φ : F →+* E) {P : ValuationSubring F}
    {Q : ValuationSubring E} (h : Q.comap φ = P) (x : F) : φ x ∈ Q ↔ x ∈ P := by
  rw [← h]; rfl

end G
end PadicSections
