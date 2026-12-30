import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FormDecomposition.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.NormBoundLevels.NormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.AncestorLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.PairsPermute
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.PointsOverBase.KonigLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Count
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Freeness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StabilizerIndex.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Cusp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.FiniteRamification
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.DiagonalCoordinateBound.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerMonotonicity.Main

namespace AbsoluteGrothendieck.W77
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds (hI : In p) : WeightZeroOneDecomposition p :=
  FormDecomposition.weightZeroOneDecomposition_of_in₂ hI
theorem levelMatricesCocycle_holds (hI : In p) : LevelMatricesCocycle p :=
  NormBoundLevels.levelMatricesCocycle_of_in₂ hI
theorem stableStepChainsExist_holds (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_holds (hI : In p) : ApproximantFamilyExists p :=
  FamilyExistence₅.approximantFamilyExists_of_in₂ hI
theorem ancestorLimitsBaseLevel_holds (hI : In p) : AncestorLimitsBaseLevel p :=
  ClassesAtPoint.cl_B0 hI (weightZeroOneDecomposition_holds hI)
theorem pairsPermuteClasses_holds (hI : In p) : PairsPermuteClasses p :=
  ClassesAtPoint.pairsPermuteClasses₂ hI
theorem limitPointProperties_holds (hI : In p) : LimitPointProperties p :=
  LimitChowForm.limitPointProperties_holds₇ hI (weightZeroOneDecomposition_holds hI) (levelMatricesCocycle_holds hI) (ancestorLimitsBaseLevel_holds hI)
theorem visibleClassSumOnChains_holds (hI : In p) : VisibleClassSumOnChains p :=
  PointsOverBase.tt_TT hI (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI)
theorem orbitCountBound_holds₄ (hI : In p) : OrbitCountBound p :=
  ChainCounting.orbitCountBound_of_pairsPermuteClasses₂ hI (levelMatricesCocycle_holds hI) (pairsPermuteClasses_holds hI) (ancestorLimitsBaseLevel_holds hI)
theorem freeness_holds₄ (hI : In p) : FreenessStatement p :=
  ChainCounting.freeness_of_limitSubgroupInProcyclic₇ hI (levelMatricesCocycle_holds hI) (pairsPermuteClasses_holds hI) (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI)
    (StabilizerIndex.limitSubgroupInProcyclic_of_ancestorLimits hI (levelMatricesCocycle_holds hI) (approximantFamilyExists_holds hI) (ancestorLimitsBaseLevel_holds hI))
theorem towerProperty_holds₄ (hI : In p) : TowerProperty p :=
  TowerExistence.to_Tow hI (approximantFamilyExists_holds hI) (limitPointProperties_holds hI) (orbitCountBound_holds₄ hI)
theorem cuspCondition_holds₅ (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_orbitCount hI (limitPointProperties_holds hI) (levelMatricesCocycle_holds hI) (orbitCountBound_holds₄ hI)
theorem classPeriodProperty_holds (hI : In p) : ClassPeriodProperty p :=
  ClassPeriods.classPeriodProperty_of_orbitCount hI (weightZeroOneDecomposition_holds hI) (levelMatricesCocycle_holds hI) (pairsPermuteClasses_holds hI) (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI) (orbitCountBound_holds₄ hI) (towerStabiliserGroup_holds hI)
theorem branchPointsFinite_holds₂ (hI : In p) : RamificationLocusFinite p :=
  TowerRamification.branchPointsFinite_of_finiteRamifiedCentres hI (FiniteCentres.finiteRamifiedCentres_of_formBound hI (limitPointProperties_holds hI) (DiagonalCoordinateBound₂.diagonal_coordinate_bound hI (limitPointProperties_holds hI) (towerStabiliserGroup_holds hI)))
theorem towerFieldIsUnionOfCurveFields_holds (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  TowerMonotonicity.t2_T2 hI (limitPointProperties_holds hI) (towerStabiliserGroup_holds hI)
theorem visibleFormCombinationOfTowerForms_holds (hI : In p) : TowerFormsPoints.VisibleFormCombinationOfTowerForms p :=
  top_of hI (weightZeroOneDecomposition_holds hI) (stableStepChainsExist_holds hI) (approximantFamilyExists_holds hI) (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI) (visibleClassSumOnChains_holds hI) (freeness_holds₄ hI) (towerProperty_holds₄ hI)
    (cuspCondition_holds₅ hI) (towerStabiliserGroup_holds hI) (classPeriodProperty_holds hI) (branchPointsFinite_holds₂ hI) (towerFieldIsUnionOfCurveFields_holds hI)

end AbsoluteGrothendieck.W77
