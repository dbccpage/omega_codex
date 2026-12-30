import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Reductions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.DeterminantData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.SenTraceWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.ConclusionAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.IndexInduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.Main

namespace AbsoluteGrothendieck.PointsSpecialisationsForms
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem senTraceEqDetWeight₂AtEveryPrime : SenTraceEqDetWeightAtEveryPrime p := GenusZeroDeterminant.senTraceEqDetWeight_holds_atEveryPrime

theorem determinantData_of_gaussFieldCocycle_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hW : GenusZeroWeightNormAtEveryPrime p) : GenusZeroDataExistenceAtEveryPrime p := GenusZeroDeterminant.determinantData_of_senTraceEqDetWeight_atEveryPrime hC hG hW (senTraceEqDetWeight₂AtEveryPrime p)

theorem formalPart_of_gaussFieldCocycle_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) : AbelRelationFormalPartAtEveryPrime p := FormalCoordinates₂.formalPart_of_gaussFieldCocycleHypotheses_atEveryPrime hC hG

theorem determinant_reduction_of_gaussFieldCocycle_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) : EigensectionDeterminantLimitAtEveryPrime p := EigensectionDeterminant.eigensection_det_of_inputs_atEveryPrime hC hG (derivationAgreementNormBound_holds p)

theorem levelsExist_of_levelEtaRankOne_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) : LevelPropertiesAtEveryPrime p :=
  Lv.levelsExist_of_visiblePointsOnCurve_atEveryPrime hC hG hR (derivationAgreementNormBound_holds p) fun _ M z _ hL hA XX hXX hab =>
    Lr.visiblePointsOnCurve_of_level_of_reps_atEveryPrime hC M z hL hA XX hXX (Lr.abelConverse_conclusion_of_abelConverseData_atEveryPrime z XX hXX hab)

theorem abelRelationGenusZero_of_gaussFieldCocycle_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) (hW : GenusZeroWeightNormAtEveryPrime p) : AbelRelationGenusZeroAtEveryPrime p :=
  Tp.abelRelationGenusZero_of_levelsExist_atEveryPrime hC hG (determinantData_of_gaussFieldCocycle_atEveryPrime p hC hG hW) (formalPart_of_gaussFieldCocycle_atEveryPrime p hC hG) (determinant_reduction_of_gaussFieldCocycle_atEveryPrime p hC hG) (levelsExist_of_levelEtaRankOne_atEveryPrime p hC hG hR) (chowFormExistence_holds p) (implicitDifferentialTrdegOne₂ p)

theorem chowFormGenusZero_of_gaussFieldCocycle_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) (hW : GenusZeroWeightNormAtEveryPrime p) : ChowFormGenusZeroAtEveryPrime p :=
  Tp.chowFormGenusZero_of_levelsExist_atEveryPrime hC hG (determinantData_of_gaussFieldCocycle_atEveryPrime p hC hG hW) (formalPart_of_gaussFieldCocycle_atEveryPrime p hC hG) (determinant_reduction_of_gaussFieldCocycle_atEveryPrime p hC hG) (levelsExist_of_levelEtaRankOne_atEveryPrime p hC hG hR) (chowFormExistence_holds p)

theorem etaComponentsExtensionBound_of_gaussFieldCocycle_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) : OldEtaComponentsExtensionBound p := Xr.etaComponentsExtensionBound_of_reductions_atEveryPrime hC hG (derivationAgreementNormBound_holds p)

theorem etaComponentsGrowthBound_of_gaussFieldCocycle_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hS : StepPropertiesAtEveryPrime p) : OldEtaComponentsGrowthBoundAtEveryPrime p := Xr.etaComponentsGrowthBound_of_extensionBound₃_atEveryPrime hC hS (etaComponentsExtensionBound_of_gaussFieldCocycle_atEveryPrime p hC hG)

end AbsoluteGrothendieck.PointsSpecialisationsForms
