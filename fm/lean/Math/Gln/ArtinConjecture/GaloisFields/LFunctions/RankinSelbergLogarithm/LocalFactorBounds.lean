import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusEigenvalueBound.Families
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.RootBounds
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.EulerProductComparison.eulerComparisonOfExponentBound_holds : ArtinGalois.EulerProductComparison.EulerComparisonOfExponentBound := by
  unfold ArtinGalois.EulerProductComparison.EulerComparisonOfExponentBound
  intro hT hMS hNP
  exact ArtinGaloisProofs.i3.main hT (ArtinGaloisProofs.msd.frobeniusEigenvalueFamilies_of_inputs hT hMS hNP)
