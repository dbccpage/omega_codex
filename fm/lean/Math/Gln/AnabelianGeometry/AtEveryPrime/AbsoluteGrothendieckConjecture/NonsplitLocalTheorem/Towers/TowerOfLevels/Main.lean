import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Transports
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Freeness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.ProcyclicStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FinitelyManyCentres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.ClassBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.StableChainsExist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.SecondTowerProperty
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.TowerExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.PointsOfTheCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.ApproximantHyperplanes

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₁₂_atEveryPrime (hI : InAtEveryPrime p) : WeightZeroOneDecompositionAtEveryPrime p :=
  Dc.weightZeroOneDecomposition_of_In_atEveryPrime hI

theorem levelMatricesCocycle_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : LevelMatricesCocycleAtEveryPrime p :=
  Nl.levelMatricesCocycle_of_In_atEveryPrime hI

theorem stableStepChainsExist_holds₇_atEveryPrime (hI : InAtEveryPrime p) : StableStepChainsExistAtEveryPrime p :=
  ScAtEveryPrime.sc_ScEx hI

theorem approximantFamilyExists_holds₁₁_atEveryPrime (hI : InAtEveryPrime p) : ApproximantFamilyExistsAtEveryPrime p :=
  Fm.approximantFamilyExists_of_In_atEveryPrime hI

theorem ancestorLimitsBaseLevel_holds₇_atEveryPrime (hI : InAtEveryPrime p) : AncestorLimitsBaseLevelAtEveryPrime p :=
  Cl.cl_B0_atEveryPrime hI (weightZeroOneDecomposition_holds₁₂_atEveryPrime hI)

theorem pairsPermuteClasses_holds₁₂_atEveryPrime (hI : InAtEveryPrime p) : PairsPermuteClassesAtEveryPrime p :=
  Cl.pairsPermuteClasses_of_In_atEveryPrime hI

theorem limitPointProperties_holds₈_atEveryPrime (hI : InAtEveryPrime p) : LimitPointPropertiesAtEveryPrime p :=
  Yy.limitPointProperties_of_ancestorLimits_atEveryPrime hI (weightZeroOneDecomposition_holds₁₂_atEveryPrime hI) (levelMatricesCocycle_holds₁₀_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₇_atEveryPrime hI)

theorem visibleClassSumOnChains_holds₇_atEveryPrime (hI : InAtEveryPrime p) : VisibleClassSumOnChainsAtEveryPrime p :=
  Tt.tt_TT_atEveryPrime hI (ancestorLimitsBaseLevel_holds₇_atEveryPrime hI) (limitPointProperties_holds₈_atEveryPrime hI)

theorem orbitCountBound_holds₁₄_atEveryPrime (hI : InAtEveryPrime p) : OrbitCountBoundAtEveryPrime p :=
  Cn.orbitCountBound_of_pairsPermute_atEveryPrime hI (levelMatricesCocycle_holds₁₀_atEveryPrime hI) (pairsPermuteClasses_holds₁₂_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₇_atEveryPrime hI)

theorem freeness_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : FreenessStatementAtEveryPrime p :=
  Cn.freeness_of_limitSubgroupInProcyclic₉_atEveryPrime hI (levelMatricesCocycle_holds₁₀_atEveryPrime hI) (pairsPermuteClasses_holds₁₂_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₇_atEveryPrime hI) (limitPointProperties_holds₈_atEveryPrime hI)
    (Ee.limitSubgroupInProcyclic_holds₄_atEveryPrime hI (levelMatricesCocycle_holds₁₀_atEveryPrime hI) (approximantFamilyExists_holds₁₁_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₇_atEveryPrime hI))

theorem towerProperty_holds₁₁_atEveryPrime (hI : InAtEveryPrime p) : TowerPropertyAtEveryPrime p :=
  To.to_Tow_atEveryPrime hI (approximantFamilyExists_holds₁₁_atEveryPrime hI) (limitPointProperties_holds₈_atEveryPrime hI) (orbitCountBound_holds₁₄_atEveryPrime hI)

theorem cuspCondition_holds₆_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p :=
  Tw.tw_Cusp_atEveryPrime hI

theorem towerStabiliserGroup_holds₈_atEveryPrime (hI : InAtEveryPrime p) : TowerStabiliserGroupAtEveryPrime p :=
  Tw.towerStabiliserGroup_of_orbitCountBound₆_atEveryPrime hI (limitPointProperties_holds₈_atEveryPrime hI) (levelMatricesCocycle_holds₁₀_atEveryPrime hI) (orbitCountBound_holds₁₄_atEveryPrime hI)

theorem towerPointProperty_holds_atEveryPrime (hI : InAtEveryPrime p) : TowerPointPropertyAtEveryPrime p :=
  Pp.towerPointProperty_of_orbitCountBound_atEveryPrime hI (weightZeroOneDecomposition_holds₁₂_atEveryPrime hI) (levelMatricesCocycle_holds₁₀_atEveryPrime hI) (pairsPermuteClasses_holds₁₂_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₇_atEveryPrime hI) (limitPointProperties_holds₈_atEveryPrime hI) (orbitCountBound_holds₁₄_atEveryPrime hI) (towerStabiliserGroup_holds₈_atEveryPrime hI)

theorem branchPointsFinite_holds₄_atEveryPrime (hI : InAtEveryPrime p) : RamificationLocusFiniteAtEveryPrime p :=
  Rm.branchPointsFinite_of_ramifiedCentresFinite₂_atEveryPrime hI (Fi.ramifiedCentresFinite_of_bound_atEveryPrime hI (limitPointProperties_holds₈_atEveryPrime hI) (Bp.levelCurveFormBound_of_limitPoint_atEveryPrime hI (limitPointProperties_holds₈_atEveryPrime hI) (towerStabiliserGroup_holds₈_atEveryPrime hI)))

theorem towerFieldIsUnionOfCurveFields_holds₉_atEveryPrime (hI : InAtEveryPrime p) : TowerFieldIsUnionOfCurveFieldsAtEveryPrime p :=
  T2.t2_T2_atEveryPrime hI (limitPointProperties_holds₈_atEveryPrime hI) (towerStabiliserGroup_holds₈_atEveryPrime hI)

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower

end
