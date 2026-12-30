import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeConvolutionCommute
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeParameters.Conjugation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeParameters.Unitary
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.xConj_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.XConj := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.XConj
  intro k _ _ r Sg S x hX v hv g
  have h := (ArtinGaloisProofs.SatakeDataUniqueness.mem_carrier_and_star_evX_inv_of_isX ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.satUnit_holds hX).2 v hv g⁻¹
  rwa [inv_inv] at h
