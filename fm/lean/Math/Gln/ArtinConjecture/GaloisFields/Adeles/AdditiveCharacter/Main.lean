import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Unramified
set_option autoImplicit false
open NumberField
theorem ArtinGalois.AdelicMeasuresSpectralDensities.zPsi_holds : ArtinGalois.AdelicMeasuresSpectralDensities.LocalAdditiveCharacterClaim := by
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.LocalAdditiveCharacterClaim ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc
  intro k _ _ r Z
  classical
  refine ⟨fun w => ⟨?_, fun h => ?_⟩, ?_⟩
  · exact ArtinGaloisProofs.AdditiveCharacterLocal.loc_cont (ψ := Z.ψ) Z.cont w
  · exact ArtinGaloisProofs.AdditiveCharacterLocal.loc_ne (ψ := Z.ψ) Z.cont Z.triv Z.ne w fun y => DFunLike.congr_fun h y
  · obtain ⟨S₀, hS⟩ := ArtinGaloisProofs.AdditiveCharacterLocal.unr_all (ψ := Z.ψ) Z.cont Z.triv Z.ne
    exact ⟨S₀, fun Sg h v hv m => hS Sg h v hv m⟩
