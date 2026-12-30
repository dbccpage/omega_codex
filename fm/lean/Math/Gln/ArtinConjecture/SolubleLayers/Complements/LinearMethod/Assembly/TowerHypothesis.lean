import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.SliceHypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem L.Fam.Partner.z82_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.z82_type _) := by
  chain% [
    ArtinGalois.ZZ.scalarTowerHidaElementExists_holds]
theorem _root_.ArtinSoluble.L.Fam.Partner.z82 : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.z82_type _) := @_root_.ArtinSoluble.L.Fam.Partner.z82_proof

end ArtinSoluble

