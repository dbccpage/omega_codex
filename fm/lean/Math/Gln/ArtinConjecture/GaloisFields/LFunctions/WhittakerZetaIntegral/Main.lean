import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.Reduction
set_option autoImplicit false

theorem ArtinGalois.LocalZetaUnfolding.coreL_holds : ArtinGalois.LocalZetaUnfolding.CoreOfCompanionIntegrable := by
  unfold ArtinGalois.LocalZetaUnfolding.CoreOfCompanionIntegrable ArtinGalois.LocalZetaUnfolding.CoreOfDualAbsoluteConvergence ArtinGalois.LocalZetaUnfolding.CoreOfElementaryZetaIdentities
  intro hI2 hE1 hCv2 hUnf hHsF hDec hSw _ hE2
  exact ArtinGaloisProofs.WhittakerZetaUnfolding.core_of hI2 hE1 hCv2 hUnf hHsF hDec hSw hE2
