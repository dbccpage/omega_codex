import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.CoefficientsFromRoots

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringExtendsAlongEmbedding

theorem exists_comap_eq {T Ω : Type} [Field T] [Field Ω] (ι : T →+* Ω) (W : ValuationSubring T) :
    ∃ Wt : ValuationSubring Ω, Wt.comap ι = W := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp W.subtype)
  refine ⟨A, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxW
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
    have hx0 : x ≠ 0 := fun h => hxW (h ▸ W.zero_mem)
    have hu : IsUnit (((ι.comp W.subtype).codRestrict A.toSubring hA) ⟨x⁻¹, hinv⟩) := by
      refine IsUnit.of_mul_eq_one (⟨ι x, hx⟩ : A.toSubring) ?_
      apply Subtype.ext
      show ι x⁻¹ * ι x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero ι).mpr hx0)]
    obtain ⟨v, hv⟩ := (IsLocalHom.map_nonunit _ hu).exists_right_inv
    have : (v : T) = x := by
      have h1 := congrArg Subtype.val hv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
      field_simp at h1
      exact h1
    exact hxW (this ▸ v.2)
  · intro hx
    exact hA ⟨x, hx⟩

end ValuationSubringExtendsAlongEmbedding
end G
end PadicSections
