import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.ComponentWithDual
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.memberLocalComponentsExist_holds : ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.MemberLocalComponentsExist := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂.MemberLocalComponentsExist ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro hH k _ _ k' L K _ _ hS T gc _ g n O _ Tw hN i τ v
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hT, -⟩ := hH
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact ArtinGaloisProofs.LocalComponentExistence.comp_ex hT Tw n hN τ (g.Qs v h).w
  · obtain ⟨φ, σ, -, hM, hσ, -⟩ := ArtinGaloisProofs.LocalComponentExistence.comp_ex hT Tw n hN τ (g.Qi v h).w
    exact ⟨φ, σ, hM, hσ⟩
