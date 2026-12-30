import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.LimitsAndMultiplicities
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.PairsPermuteClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Count02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Freeness02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.FromFiniteCentres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ThetaGenerators.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FunctionFieldTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.CompatiblePoints.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Cusp02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.Main

namespace AbsoluteGrothendieck.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_of_in₃_atEveryPrime (hI : InAtEveryPrime p) : WeightZeroOneDecompositionAtEveryPrime p :=
  Dc.weightZeroOneDecomposition_holds₁₁_atEveryPrime hI

theorem levelMatricesCocycle_of_in₃_atEveryPrime (hI : InAtEveryPrime p) : LevelMatricesCocycleAtEveryPrime p :=
  Nl.levelMatricesCocycle_holds₉_atEveryPrime hI

theorem stableStepChainsExist_of_in_atEveryPrime (hI : InAtEveryPrime p) : StableStepChainsExistAtEveryPrime p :=
  ScAtEveryPrime.sc_ScEx hI

theorem approximantFamilyExists_of_in₃_atEveryPrime (hI : InAtEveryPrime p) : ApproximantFamilyExistsAtEveryPrime p :=
  Fm.approximantFamilyExists_holds₁₀_atEveryPrime hI

theorem ancestorLimitsBaseLevel_of_in_atEveryPrime (hI : InAtEveryPrime p) : AncestorLimitsBaseLevelAtEveryPrime p :=
  Cl.cl_B0_atEveryPrime hI (weightZeroOneDecomposition_of_in₃_atEveryPrime hI)

theorem pairsPermuteClasses_of_in_atEveryPrime (hI : InAtEveryPrime p) : PairsPermuteClassesAtEveryPrime p :=
  Cl.pairsPermuteClasses_holds₁₁_atEveryPrime hI

theorem limitPointProperties_of_in_atEveryPrime (hI : InAtEveryPrime p) : LimitPointPropertiesAtEveryPrime p :=
  Yy.limitPointProperties_of_ancestorLimitsBaseLevel₆_atEveryPrime hI (weightZeroOneDecomposition_of_in₃_atEveryPrime hI) (levelMatricesCocycle_of_in₃_atEveryPrime hI) (ancestorLimitsBaseLevel_of_in_atEveryPrime hI)

theorem visibleClassSumOnChains_of_in_atEveryPrime (hI : InAtEveryPrime p) : VisibleClassSumOnChainsAtEveryPrime p :=
  Tt.tt_TT_atEveryPrime hI (ancestorLimitsBaseLevel_of_in_atEveryPrime hI) (limitPointProperties_of_in_atEveryPrime hI)

theorem orbitCountBound_of_in_atEveryPrime (hI : InAtEveryPrime p) : OrbitCountBoundAtEveryPrime p :=
  Cn.orbitCountBound_holds₁₃_atEveryPrime hI (levelMatricesCocycle_of_in₃_atEveryPrime hI) (pairsPermuteClasses_of_in_atEveryPrime hI) (ancestorLimitsBaseLevel_of_in_atEveryPrime hI)

theorem levelTower_freeness_of_in_atEveryPrime (hI : InAtEveryPrime p) : FreenessStatementAtEveryPrime p :=
  Cn.freeness_of_limitSubgroupInProcyclic₈_atEveryPrime hI (levelMatricesCocycle_of_in₃_atEveryPrime hI) (pairsPermuteClasses_of_in_atEveryPrime hI) (ancestorLimitsBaseLevel_of_in_atEveryPrime hI) (limitPointProperties_of_in_atEveryPrime hI)
    (Ee.limitSubgroupInProcyclic_holds₃_atEveryPrime hI (levelMatricesCocycle_of_in₃_atEveryPrime hI) (approximantFamilyExists_of_in₃_atEveryPrime hI) (ancestorLimitsBaseLevel_of_in_atEveryPrime hI))

theorem towerProperty_of_in_atEveryPrime (hI : InAtEveryPrime p) : TowerPropertyAtEveryPrime p :=
  To.to_Tow_atEveryPrime hI (approximantFamilyExists_of_in₃_atEveryPrime hI) (limitPointProperties_of_in_atEveryPrime hI) (orbitCountBound_of_in_atEveryPrime hI)

theorem cuspCondition_of_in_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p :=
  Tw.tw_Cusp_atEveryPrime hI

theorem towerStabiliserGroup_of_in_atEveryPrime (hI : InAtEveryPrime p) : TowerStabiliserGroupAtEveryPrime p :=
  Tw.towerStabiliserGroup_of_orbitCountBound₅_atEveryPrime hI (limitPointProperties_of_in_atEveryPrime hI) (levelMatricesCocycle_of_in₃_atEveryPrime hI) (orbitCountBound_of_in_atEveryPrime hI)

theorem levelTowerEtaComparison_of_in_atEveryPrime (hI : InAtEveryPrime p) : LevelTowerEtaComparisonAtEveryPrime p :=
  Pp.levelTowerEtaComparison_of_limitPointProperties_atEveryPrime hI (weightZeroOneDecomposition_of_in₃_atEveryPrime hI) (levelMatricesCocycle_of_in₃_atEveryPrime hI) (pairsPermuteClasses_of_in_atEveryPrime hI) (ancestorLimitsBaseLevel_of_in_atEveryPrime hI) (limitPointProperties_of_in_atEveryPrime hI) (orbitCountBound_of_in_atEveryPrime hI) (towerStabiliserGroup_of_in_atEveryPrime hI)

theorem branchPointsFinite_of_in_atEveryPrime (hI : InAtEveryPrime p) : RamificationLocusFiniteAtEveryPrime p :=
  Rm.branchPointsFinite_of_centresFinite_atEveryPrime hI (Fi.finite_centres_of_nontrivial_stabiliser_atEveryPrime hI (limitPointProperties_of_in_atEveryPrime hI) (Bp.coordinate_lower_bound_of_towerStabiliserGroup_atEveryPrime hI (limitPointProperties_of_in_atEveryPrime hI) (towerStabiliserGroup_of_in_atEveryPrime hI)))

theorem towerFieldIsUnionOfCurveFields_of_in_atEveryPrime (hI : InAtEveryPrime p) : TowerFieldIsUnionOfCurveFieldsAtEveryPrime p :=
  T2.t2_T2_atEveryPrime hI (limitPointProperties_of_in_atEveryPrime hI) (towerStabiliserGroup_of_in_atEveryPrime hI)

end AbsoluteGrothendieck.LevelTower
