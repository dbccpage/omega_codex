import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.FamilyPoint
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy.epsConstS_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy.EpsConstS := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy.EpsConstS ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems
  intro k _ _ k' L K _ _ hS T gc _ g R
  refine ⟨0, fun n _ O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw hN S M _ _ _ r _ => ?_⟩⟩⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy.EpsConstB
  intro i μ _ f _ _ _ v _ c t h _ a ε rr _ S' _ σ₁ σb σ₂ _ _ _ ω E _ _ hdual hcl _ o o' s
  obtain ⟨t', ht', φ, hφ, hm⟩ := ArtinGaloisProofs.EpsilonConstantInFamily.fam_mem hN i
  have h1 : (E.τ₁ o).Iso (E.τ₁ o') :=
    ArtinGaloisProofs.WhittakerKirillovProducts.loc_same (Nat.succ_pos _) (Filter.Eventually.of_forall fun u a ha => ha)
      ((hcl o).2.2 t' ht' φ hφ hm) ((hcl o').2.2 t' ht' φ hφ hm)
  have h2 : (E.τ₂ o).Iso (E.τ₂ o') :=
    ArtinGaloisProofs.WhittakerKirillovProducts.dual_uniq (hdual o) (ArtinGaloisProofs.WhittakerKirillovProducts.dual_of_iso h1 (hdual o'))
  rw [ArtinGaloisProofs.EpsilonConstantInFamily.eps_eq1 _ σ₁ h1, ArtinGaloisProofs.EpsilonConstantInFamily.eps_eq1 _ σ₂ h2]
