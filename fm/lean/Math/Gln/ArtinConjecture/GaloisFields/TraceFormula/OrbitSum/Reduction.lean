import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.Assembly
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.Unfolding
set_option autoImplicit false
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut

theorem j2_of (hB : IdentityOrbitProductDecomposition) (hCI : CInvAll) : ArtinGalois.AutomorphicHeckeAnalysis.Orb2.J2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Orb2.J2
  intro hZ hC hR hL hBad
  exact orbit_sum_of_pieces hC hBad (one_of hZ hCI hC (identityOrbitUnfolding_of_parametrisation identityOrbitParametrisation_holds unipotentCosetSumUnfolding_holds) hB) hR hL
end ArtinGaloisProofs.OrbitalDecomposition
