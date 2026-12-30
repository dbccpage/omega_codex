import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Families
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.HidaTower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.SliceHypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem L.Fam.Partner.towC_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.towC_type _) := by
  chain% [
    Main.Partner.F, L.Fam.Partner.moreF, L.Fam.Partner.locWell, ArtinGalois.Fam.towerImplication_holds,
    ArtinGalois.ZApU.apprExU_holds, ArtinGalois.ZV.baseFamilyExists_holds, ArtinGalois.ZV.baseChangeFamilyStatement_holds, ArtinGalois.ZV.baseChangeOpenOfInputs_holds,
    ArtinGalois.ZV.polarN_holds, ArtinGalois.ZV.jointTower_holds, ArtinGalois.FiniteOrderPointsDense.finiteOrderDenseAll_holds, ArtinGalois.ApproximantBaseChange.approximantFormsAll_holds,
    ArtinGalois.ApproximantBaseChange.baseChangeConverseAll_holds, ArtinGalois.ApproximantBaseChange.baseChangeFormAll_holds, ArtinGalois.FiniteOrderLevelPoints.cenExN_holds, ArtinGalois.BaseChangeFormConverse.torality_holds,
    ArtinGalois.SlicedFamiliesZeta.slicedFamiliesZeta_holds, ArtinGalois.ZW.powPolyN_holds, ArtinGalois.ZX.unramifiedEulerBaseChangeSatake_holds, ArtinGalois.ZX.finiteOrderCountableAll_holds]
theorem _root_.ArtinSoluble.L.Fam.Partner.towC : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.towC_type _) := @_root_.ArtinSoluble.L.Fam.Partner.towC_proof

theorem L.Fam.Partner.slicedC_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.slicedC_type _) := by
  chain% [
    Main.Partner.F, L.Fam.Partner.moreF, X.ZV.HidaExt_holds,
    L.Nodes.TowHida_holds, ArtinGalois.LevelBaseChangePoints.ptEx0N_holds, ArtinGalois.LevelBaseChangePoints.ptEx1N_holds, ArtinGalois.ApproximantBaseChange.approximantFormsAll_holds,
    ArtinGalois.ApproximantBaseChange.baseChangeConverseAll_holds, ArtinGalois.ApproximantBaseChange.baseChangeFormAll_holds, ArtinGalois.FiniteOrderLevelPoints.slicedBaseFieldOfInputs_holds, ArtinGalois.FiniteOrderLevelPoints.slicedExtensionOfInputs_holds,
    ArtinGalois.SlicedFamiliesZeta.slicedOfBaseAndExtension_holds, ArtinGalois.ZX.reachK_holds]
theorem _root_.ArtinSoluble.L.Fam.Partner.slicedC : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.slicedC_type _) := @_root_.ArtinSoluble.L.Fam.Partner.slicedC_proof

end ArtinSoluble

