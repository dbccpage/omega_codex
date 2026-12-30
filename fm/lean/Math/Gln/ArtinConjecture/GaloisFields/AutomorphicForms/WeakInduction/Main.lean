import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.SingleForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.UnramifiedCharacterTrivial
set_option autoImplicit false
open NumberField

theorem ArtinGalois.LocalConstantInductionReductions.singleFormBaseChangeReduction_holds₂ : ArtinGalois.LocalConstantInductionReductions.SingleFormBaseChangeReduction := by
  unfold ArtinGalois.LocalConstantInductionReductions.SingleFormBaseChangeReduction ArtinGalois.E.SingleFormBaseChange
  intro _ hM hB hO hUnramifiedParameterMatch hA01 L₀ K₀ _ _ _ _ hHyp σ hσ hT
  exact ArtinGaloisProofs.WeakInductionTransitivity.main_of (fun a ε r hL => ArtinGaloisProofs.WeakInductionTransitivity.minkowskiUnramifiedCharacter_holds ⟨hM, hB, hO, hL⟩
    (ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar hB.hk hB.tw)) hM hB hO hUnramifiedParameterMatch hA01 L₀ K₀ hHyp σ hσ hT
