import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.MultiplicityOne
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower ArtinGaloisProofs.ExteriorPowerWeights

theorem ArtinGalois.HarmonicFormComparison.exteriorWeightSpace_holds : ArtinGalois.HarmonicFormComparison.WtC := by
  unfold ArtinGalois.HarmonicFormComparison.WtC
  intro B D j t v hv hwt
  by_cases h : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j)
  · have hn : positiveRootVector D j = nv D j h.some := by
      funext m; simp [positiveRootVector, h, nv]
    have hS : v ∈ S D j h.some t := by
      refine Submodule.span_le.2 ?_ hv
      rintro w ⟨k, hk, rfl⟩
      have := exteriorPairMap_mem_of_unitaryCompact D j h.some t k hk (w0 D j h.some t) (w0_mem D j h.some t)
      rw [hn]
      exact this
    have hw := hwt (k0 D) (k0_tor D)
    rw [sumPositiveRoots_character_regularElement D j h.some] at hw
    obtain ⟨c, hc⟩ := wt_main D j h.some t v hS hw
    refine ⟨c, ?_⟩
    rw [hc, hn]
    rfl
  · have hn : positiveRootVector D j = 0 := by
      funext m; simp [positiveRootVector, h]
    have hβ : 0 < D.β := beta_pos D
    have hz1 : exteriorPower.ιMulti ℂ D.β (positiveRootVector D j) = 0 := by
      rw [hn]; exact AlternatingMap.map_coord_zero _ ⟨0, hβ⟩ rfl
    have hz2 : exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t)) = 0 :=
      AlternatingMap.map_coord_zero _ (Fin.castAdd 1 ⟨0, hβ⟩) (by rw [Fin.append_left, hn]; rfl)
    refine ⟨0, ?_⟩
    rw [hz1, hz2, zero_smul]
    have hbot : v ∈ (⊥ : Submodule ℂ (⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D))) := by
      refine Submodule.span_le.2 ?_ hv
      rintro w ⟨k, hk, rfl⟩
      rw [hz1, hz2, map_zero, map_zero]
      exact Submodule.zero_mem _
    simpa using hbot
