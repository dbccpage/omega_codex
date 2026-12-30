import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Defs
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.Main
set_option autoImplicit false

theorem ArtinGalois.GaussianLocalMoments.hProb_holds : ArtinGalois.GaussianLocalMoments.LocalHaarProbabilities := by
  unfold ArtinGalois.GaussianLocalMoments.LocalHaarProbabilities
  intro k k' L K _ _ _ _ hS T Tw n gc D v
  exact ArtinGaloisProofs.CompactGroupHaarGrading.worldOfWeightMass_haar_isProbabilityMeasure T Tw n gc D v
