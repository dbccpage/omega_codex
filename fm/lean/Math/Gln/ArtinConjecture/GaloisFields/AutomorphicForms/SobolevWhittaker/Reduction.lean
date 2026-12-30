import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.CoefficientSupBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.IntegralBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.SobolevInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.LevelBound
import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
set_option autoImplicit false
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

theorem whittakerSobolevInequality_of (h1 : CubeJacobianBound) (h2 : LevelVolumeBound) : WhittakerSobolevInequality := asm pu pb1 (pb2_of (invariantL1Bound_of_pieces h1 h2)) pc

theorem whittakerSobolevClaim_of (h1 : CubeJacobianBound) (h2 : LevelVolumeBound) : ArtinGalois.BaseChangeLemmaOfInputs.WhittakerSobolevClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.WhittakerSobolevClaim
  exact whittakerSobolevInequality_of h1 h2

end ArtinGaloisProofs.WhittakerSobolevBound
