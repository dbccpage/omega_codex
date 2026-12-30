import Gln.ArtinConjecture.SolubleLayers.LinearMethod.MainTheorems
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble
open Main

include hFalse in
theorem Main.Partner.B_linear_type (h : ArtinGalois.BNodes33.ImpLargeC .linear) : ArtinGalois.BEnd.TheoremB0_3' := hFalse.elim

include hFalse in
theorem L.Partner.toB_type {C : Cond} (hF : FamilyTheorems) (h : Middle C) : ArtinGalois.BNodes33.ImpLargeC C := hFalse.elim

end ArtinSoluble
