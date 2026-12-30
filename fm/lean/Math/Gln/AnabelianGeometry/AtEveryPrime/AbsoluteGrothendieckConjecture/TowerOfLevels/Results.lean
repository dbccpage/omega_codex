import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Results
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.AncestorLimits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.PairsPermute
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Count
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Freeness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StabilizerIndex.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.FiniteRamification
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerMonotonicity.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.PointsOverBase.KonigLemma
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Cusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Main

namespace AbsoluteGrothendieck.W77
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds_atEveryPrime (hI : InAtEveryPrime p) : WeightZeroOneDecompositionAtEveryPrime p :=
  FormDecomposition.weightZeroOneDecomposition_of_in₂_atEveryPrime hI

theorem levelMatricesCocycle_holds_atEveryPrime (hI : InAtEveryPrime p) : LevelMatricesCocycleAtEveryPrime p :=
  NormBoundLevels.levelMatricesCocycle_of_in₂_atEveryPrime hI

theorem stableStepChainsExist_holds_atEveryPrime (hI : InAtEveryPrime p) : StableStepChainsExistAtEveryPrime p :=
  ScAtEveryPrime.sc_ScEx hI

theorem approximantFamilyExists_holds_atEveryPrime (hI : InAtEveryPrime p) : ApproximantFamilyExistsAtEveryPrime p :=
  FamilyExistence₅.approximantFamilyExists_of_in₂_atEveryPrime hI

theorem ancestorLimitsBaseLevel_holds_atEveryPrime (hI : InAtEveryPrime p) : AncestorLimitsBaseLevelAtEveryPrime p :=
  ClassesAtPoint.cl_B0_atEveryPrime hI (weightZeroOneDecomposition_holds_atEveryPrime hI)

theorem pairsPermuteClasses_holds_atEveryPrime (hI : InAtEveryPrime p) : PairsPermuteClassesAtEveryPrime p :=
  ClassesAtPoint.pairsPermuteClasses₂AtEveryPrime hI

theorem limitPointProperties_holds_atEveryPrime (hI : InAtEveryPrime p) : LimitPointPropertiesAtEveryPrime p :=
  LimitChowForm.limitPointProperties_holds₇_atEveryPrime hI (weightZeroOneDecomposition_holds_atEveryPrime hI) (levelMatricesCocycle_holds_atEveryPrime hI) (ancestorLimitsBaseLevel_holds_atEveryPrime hI)

theorem visibleClassSumOnChains_holds_atEveryPrime (hI : InAtEveryPrime p) : VisibleClassSumOnChainsAtEveryPrime p :=
  PointsOverBase.tt_TT_atEveryPrime hI (ancestorLimitsBaseLevel_holds_atEveryPrime hI) (limitPointProperties_holds_atEveryPrime hI)

theorem orbitCountBound_holds₄_atEveryPrime (hI : InAtEveryPrime p) : OrbitCountBoundAtEveryPrime p :=
  ChainCounting.orbitCountBound_of_pairsPermuteClasses₂_atEveryPrime hI (levelMatricesCocycle_holds_atEveryPrime hI) (pairsPermuteClasses_holds_atEveryPrime hI) (ancestorLimitsBaseLevel_holds_atEveryPrime hI)

theorem freeness_holds₄_atEveryPrime (hI : InAtEveryPrime p) : FreenessStatementAtEveryPrime p :=
  ChainCounting.freeness_of_limitSubgroupInProcyclic₇_atEveryPrime hI (levelMatricesCocycle_holds_atEveryPrime hI) (pairsPermuteClasses_holds_atEveryPrime hI) (ancestorLimitsBaseLevel_holds_atEveryPrime hI) (limitPointProperties_holds_atEveryPrime hI)
    (StabilizerIndex.limitSubgroupInProcyclic_of_ancestorLimits_atEveryPrime hI (levelMatricesCocycle_holds_atEveryPrime hI) (approximantFamilyExists_holds_atEveryPrime hI) (ancestorLimitsBaseLevel_holds_atEveryPrime hI))

theorem towerProperty_holds₄_atEveryPrime (hI : InAtEveryPrime p) : TowerPropertyAtEveryPrime p :=
  TowerExistence.to_Tow_atEveryPrime hI (approximantFamilyExists_holds_atEveryPrime hI) (limitPointProperties_holds_atEveryPrime hI) (orbitCountBound_holds₄_atEveryPrime hI)

theorem cuspCondition_holds₅_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p :=
  Tw.tw_Cusp_atEveryPrime hI

theorem towerStabiliserGroup_holds_atEveryPrime (hI : InAtEveryPrime p) : TowerStabiliserGroupAtEveryPrime p :=
  Tw.towerStabiliserGroup_of_orbitCount_atEveryPrime hI (limitPointProperties_holds_atEveryPrime hI) (levelMatricesCocycle_holds_atEveryPrime hI) (orbitCountBound_holds₄_atEveryPrime hI)

theorem classPeriodProperty_holds_atEveryPrime (hI : InAtEveryPrime p) : ClassPeriodPropertyAtEveryPrime p :=
  ClassPeriods.classPeriodProperty_of_orbitCount_atEveryPrime hI (weightZeroOneDecomposition_holds_atEveryPrime hI) (levelMatricesCocycle_holds_atEveryPrime hI) (pairsPermuteClasses_holds_atEveryPrime hI) (ancestorLimitsBaseLevel_holds_atEveryPrime hI) (limitPointProperties_holds_atEveryPrime hI) (orbitCountBound_holds₄_atEveryPrime hI) (towerStabiliserGroup_holds_atEveryPrime hI)

theorem branchPointsFinite_holds₂_atEveryPrime (hI : InAtEveryPrime p) : RamificationLocusFiniteAtEveryPrime p :=
  TowerRamification.branchPointsFinite_of_finiteRamifiedCentres_atEveryPrime hI (FiniteCentres.finiteRamifiedCentres_of_formBound_atEveryPrime hI (limitPointProperties_holds_atEveryPrime hI) (DiagonalCoordinateBound₂.diagonal_coordinate_bound_atEveryPrime hI (limitPointProperties_holds_atEveryPrime hI) (towerStabiliserGroup_holds_atEveryPrime hI)))

theorem towerFieldIsUnionOfCurveFields_holds_atEveryPrime (hI : InAtEveryPrime p) : TowerFieldIsUnionOfCurveFieldsAtEveryPrime p :=
  TowerMonotonicity.t2_T2_atEveryPrime hI (limitPointProperties_holds_atEveryPrime hI) (towerStabiliserGroup_holds_atEveryPrime hI)

theorem visibleFormCombinationOfTowerForms_holds_atEveryPrime (hI : InAtEveryPrime p) : TowerFormsPoints.VisibleFormCombinationOfTowerFormsAtEveryPrime p :=
  top_of_atEveryPrime hI (weightZeroOneDecomposition_holds_atEveryPrime hI) (stableStepChainsExist_holds_atEveryPrime hI) (approximantFamilyExists_holds_atEveryPrime hI) (ancestorLimitsBaseLevel_holds_atEveryPrime hI) (limitPointProperties_holds_atEveryPrime hI) (visibleClassSumOnChains_holds_atEveryPrime hI) (freeness_holds₄_atEveryPrime hI) (towerProperty_holds₄_atEveryPrime hI)
    (cuspCondition_holds₅_atEveryPrime hI) (towerStabiliserGroup_holds_atEveryPrime hI) (classPeriodProperty_holds_atEveryPrime hI) (branchPointsFinite_holds₂_atEveryPrime hI) (towerFieldIsUnionOfCurveFields_holds_atEveryPrime hI)

end AbsoluteGrothendieck.W77
