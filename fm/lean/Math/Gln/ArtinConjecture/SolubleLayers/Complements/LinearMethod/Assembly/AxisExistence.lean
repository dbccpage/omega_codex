import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Part03
import Gln.ArtinConjecture.SolubleLayers.Complements.Main.FamilyHypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem Main.Partner.B2_proof : type_of% (@_root_.ArtinSoluble.Main.Partner.B2_type _) := by
  have h : ArtinGalois.J3.PartnerB2 := by chain% [
    ArtinSoluble.X.Fr.PartnerB2_holds, ArtinGalois.BNodes.seed_holds, ArtinGalois.BNodes2.totallyComplexNotCMClaims_holds, ArtinGalois.BNodes2.splitUnramifiedFieldClaims_holds,
    ArtinGalois.BNodes2.dihedralStepTotallyRealClaims_holds, ArtinGalois.BNodes2.twoStepTowerUnramifiedClaims_holds, ArtinGalois.Data.b1_1_holds]
  intros; apply h <;> assumption
theorem _root_.ArtinSoluble.Main.Partner.B2 : type_of% (@_root_.ArtinSoluble.Main.Partner.B2_type _) := @_root_.ArtinSoluble.Main.Partner.B2_proof

end ArtinSoluble
