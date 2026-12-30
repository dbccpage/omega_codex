import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.LocalGlobalCompatibilityInputs
open ArtinGaloisProofs.HeckeCharacterExtension₂

theorem extC_holds : IdeleClassCharacterExtension := by
  intro F _ _ B ξ hB hξ hF
  let H : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ F) := B.comap (Φ (F := F)).symm.toMulEquiv.toMonoidHom
  have memH : ∀ x : AutomorphicRepresentationsGL.IdeleGroup₃ F, x ∈ H ↔ (Φ (F := F)).symm x ∈ B := fun x => Iff.rfl
  have hH : IsClosed (H : Set (AutomorphicRepresentationsGL.IdeleGroup₃ F)) := hB.preimage (Φ (F := F)).symm.toHomeomorph.continuous
  let r : H →* B :=
    { toFun := fun h => ⟨(Φ (F := F)).symm h.1, h.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
  have rc : Continuous r :=
    ((Φ (F := F)).symm.toHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  let μ : H →* ℂˣ := Circle.toUnits.comp (ξ.comp r)
  have μc : Continuous μ :=
    Units.continuous_iff.2 ⟨continuous_subtype_val.comp (hξ.comp rc),
      (continuous_subtype_val.comp (hξ.comp rc)).inv₀ fun h => Circle.coe_ne_zero _⟩
  have μv : ∀ h : H, (μ h : ℂ) = ξ (r h) := fun h => rfl
  have μn : ∀ h : H, ‖(μ h : ℂ)‖ = 1 := fun h => by rw [μv]; exact Circle.norm_coe _
  have μr : ∀ a : Fˣ, ∃ h : AutomorphicRepresentationsGL.principalIdele₂ F a ∈ H, μ ⟨_, h⟩ = 1 := fun a => by
    obtain ⟨hm, h1⟩ := hF a
    have e : (Φ (F := F)).symm (AutomorphicRepresentationsGL.principalIdele₂ F a) = Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom a := by
      rw [← Φ_rat, ContinuousMulEquiv.symm_apply_apply]
    have hmem : AutomorphicRepresentationsGL.principalIdele₂ F a ∈ H := (memH _).2 (e ▸ hm)
    refine ⟨hmem, Units.ext ?_⟩
    rw [μv, Units.val_one]
    have : r ⟨_, hmem⟩ = ⟨_, hm⟩ := Subtype.ext e
    rw [this, h1, Circle.coe_one]
  obtain ⟨χ, χn, χe⟩ := SolubleTowers.Xc.extC' SolubleTowers.extA H μ hH μc μn μr
  let χ' : (RamanujanSelberg.Ad F)ˣ →* Circle := SolubleTowers.Xc.toC (χ.χ.comp (Φ (F := F)).toMulEquiv.toMonoidHom) fun g => χn _
  have χv : ∀ g, (χ' g : ℂ) = χ.χ (Φ g) := fun g => rfl
  refine ⟨χ', ⟨SolubleTowers.Xc.continuous_toCircle_character _ _ (χ.cont.comp (Φ (F := F)).toHomeomorph.continuous), fun y => Circle.ext ?_⟩, fun y => Circle.ext ?_⟩
  · rw [χv, Φ_rat, χ.triv, Units.val_one, Circle.coe_one]
  · have hy : Φ y.1 ∈ H := (memH _).2 (by rw [ContinuousMulEquiv.symm_apply_apply]; exact y.2)
    rw [χv]
    have := χe ⟨_, hy⟩
    rw [this, μv]
    congr 2
    exact Subtype.ext (ContinuousMulEquiv.symm_apply_apply _ _)

end ArtinGalois.LocalGlobalCompatibilityInputs
