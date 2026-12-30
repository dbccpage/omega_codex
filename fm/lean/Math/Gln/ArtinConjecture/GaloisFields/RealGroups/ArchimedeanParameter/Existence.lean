import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanParameter.RealParameter
import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanParameter.RankZero
set_option autoImplicit false

theorem ArtinGalois.TopN2.nParEx_holds : ArtinGalois.TopN2.NParEx := by
  unfold ArtinGalois.TopN2.NParEx ArtinGalois.TopN.ParExists
  intro _ F _ _ n φ hc hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun w hw => ArtinGaloisProofs.ArchimedeanParameterExistence.exists_realParameter_rank_zero hc hs w hw, fun w hw => ArtinGaloisProofs.ArchimedeanParameterExistence.exists_complexParameter_rank_zero hc hs w hw⟩
  · obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
    obtain ⟨π, -, -, h2⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds F n e hn he).1 φ hc hs
    exact ⟨fun w hw => ⟨_, ArtinGaloisProofs.ArchimedeanParameterExistence.parR_from e he h2 w hw⟩,
      fun w hw => ⟨_, ArtinGaloisProofs.StepInfinitesimalCharacter.parC_form_of_representation e he h2 w hw⟩⟩
