import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.JointSpectralRepresentation
import Gln.ArtinConjecture.GaloisFields.Adeles.VolumeGrowth.PolynomialBoundKey
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Kx.haarPolynomialVolumeGrowthClaim_holds : ArtinGalois.AutomorphicHeckeAnalysis.Kx.HaarPolynomialVolumeGrowthClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Kx.HaarPolynomialVolumeGrowthClaim ArtinGalois.AutomorphicHeckeAnalysis.Kx.HaarPolynomialVolumeGrowth
  intro k _ _ _ r Z hr
  exact fun Ω hΩ => ArtinGaloisProofs.ArchimedeanDecompositionKey.main Z hr Ω hΩ
