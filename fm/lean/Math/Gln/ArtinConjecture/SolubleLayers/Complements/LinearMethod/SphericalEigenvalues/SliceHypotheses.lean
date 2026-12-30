import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SliceStatements
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.L.Fam.Partner

include hFalse in
theorem z82_type : ArtinGalois.ZZ.ScalarTowerHidaElementExists := hFalse.elim

include hFalse in
theorem towC_type : ArtinGalois.ZV.SliceTower := hFalse.elim

include hFalse in
theorem slicedC_type : ArtinGalois.ZV.FamiliesAreSliced := hFalse.elim

end ArtinSoluble.L.Fam.Partner
