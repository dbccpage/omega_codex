import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.VanishingDerivatives
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalMoments.VanishingDerivatives
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical
noncomputable section
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

theorem ArtinGalois.GaussianLocalMoments.gaussianMomentsOfDerivatives_holds : ArtinGalois.GaussianLocalMoments.GaussianMomentsOfDerivatives := by
  unfold ArtinGalois.GaussianLocalMoments.GaussianMomentsOfDerivatives ArtinGalois.GaussianLocalMoments.LowDegreeMomentsGaussian
  intro h k k' L K _ _ _ _ hS T Tw n gc D hP
  exact ArtinGaloisProofs.LocalMomentDerivative.localMeanExpansion_of _ hP (h k k' L K hS T Tw n gc D hP)
