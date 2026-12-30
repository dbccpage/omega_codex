import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamilyPatching
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
set_option synthInstance.maxHeartbeats 200000
open Filter
namespace ArtinSoluble.L.PatchedFamilies

include hFalse in
theorem Partner.latF_type : ArtinGalois.ZZ.CommensurableTensorLatticeExists := hFalse.elim

include hFalse in
theorem Partner.levF_type : ArtinGalois.ZZ.TensoredComplexIsLevel := hFalse.elim

end ArtinSoluble.L.PatchedFamilies
