import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
import Gln.ArtinConjecture.GaloisFields.RealGroups.CapelliOperator.BorelEigenvalue
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.L4.yArchCap_holds : ArtinGalois.AutomorphicHeckeAnalysis.L4.YArchCap := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.YArchCap
  intro h
  exact ArtinGaloisProofs.ArchCapelliSobolev.archCap_of_capMeas h
