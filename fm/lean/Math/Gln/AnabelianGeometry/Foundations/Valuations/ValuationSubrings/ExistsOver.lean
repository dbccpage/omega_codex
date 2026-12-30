import Mathlib

namespace PadicSections
namespace G
namespace ValuationSubringExistsOver

theorem exists_over {L Y : Type} [Field L] [Field Y] [Algebra L Y] (V : ValuationSubring L) :
    ∃ W : ValuationSubring Y, W.comap (algebraMap L Y) = V := by
  let f : V →+* Y := (algebraMap L Y).comp V.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨B, ?_⟩
  apply le_antisymm
  · intro y hy
    by_contra hyV
    have hy0 : y ≠ 0 := fun h => hyV (h ▸ V.zero_mem)
    have hinv : y⁻¹ ∈ V := (V.mem_or_inv_mem y).resolve_left hyV
    have hnu : ¬ IsUnit (⟨y⁻¹, hinv⟩ : V) := by
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have : ((u⁻¹ : Vˣ) : V).1 = y := by
        have h1 : ((u⁻¹ : Vˣ) : V).1 * (u : V).1 = 1 := by
          rw [← Subring.coe_mul, Units.inv_mul]; rfl
        rw [hu'] at h1
        field_simp at h1
        simpa using h1
      exact hyV (this ▸ ((u⁻¹ : Vˣ) : V).2)
    apply hnu
    apply hloc.map_nonunit
    have hyB : algebraMap L Y y ∈ B := hy
    refine ⟨⟨_, ⟨algebraMap L Y y, hyB⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      simp [f, RingHom.codRestrict, map_inv₀, hy0]
    · apply Subtype.ext
      simp [f, RingHom.codRestrict, map_inv₀, hy0]
  · intro x hx
    exact hB ⟨x, hx⟩

end ValuationSubringExistsOver
end G
end PadicSections
