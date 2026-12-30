import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.HeckeWords.CommutingOperators
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.S3.xComm_holds : ArtinGalois.AutomorphicHeckeAnalysis.S3.SphericalHeckeCommuteClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.S3.SphericalHeckeCommuteClaim ArtinGalois.AutomorphicHeckeAnalysis.S3.HeckeCommuteSphericalL2 ArtinGalois.AdelicMeasuresSpectralDensities.ForallCMFieldData
  intro k _ _ _ r Z _ Sg u p p' y y' hu hp hp'
  exact ArtinGaloisProofs.HeckeCommutativity.comm p p' y y' u (hu.2.2.1 p hp)
