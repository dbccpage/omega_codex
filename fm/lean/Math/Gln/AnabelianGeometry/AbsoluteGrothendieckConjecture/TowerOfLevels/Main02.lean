import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Main02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.LimitsAndMultiplicities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.PairsPermuteClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.CompatiblePoints.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Count02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Freeness02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FunctionFieldTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Main02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Cusp02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.FromFiniteCentres
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.Main02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.CoordinateLowerBound.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ThetaGenerators.Main

namespace AbsoluteGrothendieck.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_of_in₃ (hI : In p) : WeightZeroOneDecomposition p :=
  Dc.weightZeroOneDecomposition_holds₁₁ hI
theorem levelMatricesCocycle_of_in₃ (hI : In p) : LevelMatricesCocycle p :=
  Nl.levelMatricesCocycle_holds₉ hI
theorem stableStepChainsExist_of_in (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_of_in₃ (hI : In p) : ApproximantFamilyExists p :=
  Fm.approximantFamilyExists_holds₁₀ hI
theorem ancestorLimitsBaseLevel_of_in (hI : In p) : AncestorLimitsBaseLevel p :=
  Cl.cl_B0 hI (weightZeroOneDecomposition_of_in₃ hI)
theorem pairsPermuteClasses_of_in (hI : In p) : PairsPermuteClasses p :=
  Cl.pairsPermuteClasses_holds₁₁ hI
theorem limitPointProperties_of_in (hI : In p) : LimitPointProperties p :=
  Yy.limitPointProperties_of_ancestorLimitsBaseLevel₆ hI (weightZeroOneDecomposition_of_in₃ hI) (levelMatricesCocycle_of_in₃ hI) (ancestorLimitsBaseLevel_of_in hI)
theorem visibleClassSumOnChains_of_in (hI : In p) : VisibleClassSumOnChains p :=
  Tt.tt_TT hI (ancestorLimitsBaseLevel_of_in hI) (limitPointProperties_of_in hI)
theorem orbitCountBound_of_in (hI : In p) : OrbitCountBound p :=
  Cn.orbitCountBound_holds₁₃ hI (levelMatricesCocycle_of_in₃ hI) (pairsPermuteClasses_of_in hI) (ancestorLimitsBaseLevel_of_in hI)
theorem levelTower_freeness_of_in (hI : In p) : FreenessStatement p :=
  Cn.freeness_of_limitSubgroupInProcyclic₈ hI (levelMatricesCocycle_of_in₃ hI) (pairsPermuteClasses_of_in hI) (ancestorLimitsBaseLevel_of_in hI) (limitPointProperties_of_in hI)
    (Ee.limitSubgroupInProcyclic_holds₃ hI (levelMatricesCocycle_of_in₃ hI) (approximantFamilyExists_of_in₃ hI) (ancestorLimitsBaseLevel_of_in hI))
theorem towerProperty_of_in (hI : In p) : TowerProperty p :=
  To.to_Tow hI (approximantFamilyExists_of_in₃ hI) (limitPointProperties_of_in hI) (orbitCountBound_of_in hI)
theorem cuspCondition_of_in (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_of_in (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_orbitCountBound₅ hI (limitPointProperties_of_in hI) (levelMatricesCocycle_of_in₃ hI) (orbitCountBound_of_in hI)
theorem levelTowerEtaComparison_of_in (hI : In p) : LevelTowerEtaComparison p :=
  Pp.levelTowerEtaComparison_of_limitPointProperties hI (weightZeroOneDecomposition_of_in₃ hI) (levelMatricesCocycle_of_in₃ hI) (pairsPermuteClasses_of_in hI) (ancestorLimitsBaseLevel_of_in hI) (limitPointProperties_of_in hI) (orbitCountBound_of_in hI) (towerStabiliserGroup_of_in hI)
theorem branchPointsFinite_of_in (hI : In p) : RamificationLocusFinite p :=
  Rm.branchPointsFinite_of_centresFinite hI (Fi.finite_centres_of_nontrivial_stabiliser hI (limitPointProperties_of_in hI) (Bp.coordinate_lower_bound_of_towerStabiliserGroup hI (limitPointProperties_of_in hI) (towerStabiliserGroup_of_in hI)))
theorem towerFieldIsUnionOfCurveFields_of_in (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  T2.t2_T2 hI (limitPointProperties_of_in hI) (towerStabiliserGroup_of_in hI)

end AbsoluteGrothendieck.LevelTower
