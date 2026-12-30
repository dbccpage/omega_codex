import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.ConductorZeroCharacter
set_option autoImplicit false

theorem ArtinGalois.DualConjugateEpsilonInputs.epsShapeX_holds : ArtinGalois.DualConjugateEpsilonInputs.EpsShapeX := by
  unfold ArtinGalois.DualConjugateEpsilonInputs.EpsShapeX
  exact ArtinGaloisProofs.epsShape.epsShape_of
