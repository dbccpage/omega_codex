import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Statements

noncomputable section

namespace PadicSections
namespace G

open B

theorem separatingElementDescent_holds : SeparatingElementDescent := by
  intro k₁ F F' _ _ _ _ _ _ _ p z' hfin hgal hF hz'S hfix
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (E := F') z').2 hfix
  refine ⟨z, hz, ?_⟩
  obtain ⟨hAC, hp, hch, hfg, -, htr', hsep'⟩ := hz'S
  let φ : F →ₐ[k₁] F' := IsScalarTower.toAlgHom k₁ F F'
  have htr : Transcendental k₁ z := by
    intro h
    apply htr'
    rw [← hz]
    exact h.algHom φ
  refine ⟨hAC, hp, hch, hfg, hF, htr, ?_⟩
  set K := IntermediateField.adjoin k₁ ({z} : Set F)
  set K' := IntermediateField.adjoin k₁ ({z'} : Set F')
  have hmap : K.map φ = K' := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    show IntermediateField.adjoin k₁ {algebraMap F F' z} = _
    rw [hz]
  have hmem : ∀ a : K, φ a ∈ K' := fun a => by
    rw [← hmap]; exact ⟨a, a.2, rfl⟩
  let ψ : K →+* K' := (φ.toRingHom.comp K.val.toRingHom).codRestrict K'.toSubalgebra.toSubsemiring
    (fun a => hmem a)
  let _ : Algebra K K' := ψ.toAlgebra
  have : IsScalarTower K K' F' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable K K' := by
    refine ⟨fun x => ?_⟩
    have hx : (x : F') ∈ K.map φ := by rw [hmap]; exact x.2
    obtain ⟨a, ha, hax⟩ := hx
    have : x = algebraMap K K' ⟨a, ha⟩ := Subtype.ext hax.symm
    rw [this]
    exact isSeparable_algebraMap _
  have : Algebra.IsSeparable K F' := Algebra.IsSeparable.trans K K' F'
  exact Algebra.isSeparable_tower_bot_of_isSeparable K F F'

end G
end PadicSections
