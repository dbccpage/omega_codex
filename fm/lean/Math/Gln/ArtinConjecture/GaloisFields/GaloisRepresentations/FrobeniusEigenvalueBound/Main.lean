import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.SatakeExponentBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusEigenvalueBound.Families
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.PW.mSdN2_holds : ArtinGalois.PW.SatakeExponentDataBoundOfInputs := by
  unfold ArtinGalois.PW.SatakeExponentDataBoundOfInputs
  intro hT hMS hfix hNP
  exact ⟨ArtinGaloisProofs.msd.frobeniusEigenvalueFamilies_of_inputs hT hMS hNP, ArtinGaloisProofs.msd.satakeExponentBelowHalf_of_muellerSpeh hT hfix hNP⟩
