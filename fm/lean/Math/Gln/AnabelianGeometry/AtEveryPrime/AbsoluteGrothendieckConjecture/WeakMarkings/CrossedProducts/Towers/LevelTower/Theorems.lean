import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.TransportChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FreeAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ProcyclicStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FinitelyManyCentres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.EtaBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.StableChainExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.TowerGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.TowerExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.CurvePointsInTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ApproximantHyperplanes

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : WeightZeroOneDecompositionAtEveryPrime p :=
  Dc.weightZeroOneDecomposition_of_inputs₂_atEveryPrime hI

theorem levelMatricesCocycle_holds₈_atEveryPrime (hI : InAtEveryPrime p) : LevelMatricesCocycleAtEveryPrime p :=
  Nl.levelMatricesCocycle_of_inputs₃_atEveryPrime hI

theorem stableStepChainsExist_holds₆_atEveryPrime (hI : InAtEveryPrime p) : StableStepChainsExistAtEveryPrime p :=
  ScAtEveryPrime.sc_ScEx hI

theorem approximantFamilyExists_holds₉_atEveryPrime (hI : InAtEveryPrime p) : ApproximantFamilyExistsAtEveryPrime p :=
  Fm.approximantFamilyExists_of_inputs₂_atEveryPrime hI

theorem ancestorLimitsBaseLevel_holds₆_atEveryPrime (hI : InAtEveryPrime p) : AncestorLimitsBaseLevelAtEveryPrime p :=
  Cl.cl_B0_atEveryPrime hI (weightZeroOneDecomposition_holds₁₀_atEveryPrime hI)

theorem pairsPermuteClasses_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : PairsPermuteClassesAtEveryPrime p :=
  Cl.pairsPermuteClasses_of_inputs₂_atEveryPrime hI

theorem limitPointProperties_holds₆_atEveryPrime (hI : InAtEveryPrime p) : LimitPointPropertiesAtEveryPrime p :=
  Yy.limitPointProperties_of_ancestorLimitsBaseLevel₅_atEveryPrime hI (weightZeroOneDecomposition_holds₁₀_atEveryPrime hI) (levelMatricesCocycle_holds₈_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₆_atEveryPrime hI)

theorem visibleClassSumOnChains_holds₆_atEveryPrime (hI : InAtEveryPrime p) : VisibleClassSumOnChainsAtEveryPrime p :=
  Tt.tt_TT_atEveryPrime hI (ancestorLimitsBaseLevel_holds₆_atEveryPrime hI) (limitPointProperties_holds₆_atEveryPrime hI)

theorem orbitCountBound_holds₁₂_atEveryPrime (hI : InAtEveryPrime p) : OrbitCountBoundAtEveryPrime p :=
  Cn.orbitCountBound_of_cocycle_atEveryPrime hI (levelMatricesCocycle_holds₈_atEveryPrime hI) (pairsPermuteClasses_holds₁₀_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₆_atEveryPrime hI)

theorem freeness_holds₉_atEveryPrime (hI : InAtEveryPrime p) : FreenessStatementAtEveryPrime p :=
  Cn.freeness_of_limitSubgroupInProcyclic₆_atEveryPrime hI (levelMatricesCocycle_holds₈_atEveryPrime hI) (pairsPermuteClasses_holds₁₀_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₆_atEveryPrime hI) (limitPointProperties_holds₆_atEveryPrime hI)
    (Ee.limitSubgroupInProcyclic_of_cocycle_atEveryPrime hI (levelMatricesCocycle_holds₈_atEveryPrime hI) (approximantFamilyExists_holds₉_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₆_atEveryPrime hI))

theorem towerProperty_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : TowerPropertyAtEveryPrime p :=
  To.to_Tow_atEveryPrime hI (approximantFamilyExists_holds₉_atEveryPrime hI) (limitPointProperties_holds₆_atEveryPrime hI) (orbitCountBound_holds₁₂_atEveryPrime hI)

theorem cuspCondition_holds₄_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p :=
  Tw.tw_Cusp_atEveryPrime hI

theorem towerStabiliserGroup_holds₇_atEveryPrime (hI : InAtEveryPrime p) : TowerStabiliserGroupAtEveryPrime p :=
  Tw.towerStabiliserGroup_of_limitPointProperties_atEveryPrime hI (limitPointProperties_holds₆_atEveryPrime hI) (levelMatricesCocycle_holds₈_atEveryPrime hI) (orbitCountBound_holds₁₂_atEveryPrime hI)

theorem etaBoundProperty_holds_atEveryPrime (hI : InAtEveryPrime p) : EtaBoundPropertyAtEveryPrime p :=
  Pp.etaBoundProperty_of_orbitCountBound_atEveryPrime hI (weightZeroOneDecomposition_holds₁₀_atEveryPrime hI) (levelMatricesCocycle_holds₈_atEveryPrime hI) (pairsPermuteClasses_holds₁₀_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₆_atEveryPrime hI) (limitPointProperties_holds₆_atEveryPrime hI) (orbitCountBound_holds₁₂_atEveryPrime hI) (towerStabiliserGroup_holds₇_atEveryPrime hI)

theorem branchPointsFinite_holds₃_atEveryPrime (hI : InAtEveryPrime p) : RamificationLocusFiniteAtEveryPrime p :=
  Rm.branchPointsFinite_of_ramifiedCentresFinite_atEveryPrime hI (Fi.ramifiedCentresFinite_of_form_bound_atEveryPrime hI (limitPointProperties_holds₆_atEveryPrime hI) (Bp.diagonal_coordinate_bound₂_atEveryPrime hI (limitPointProperties_holds₆_atEveryPrime hI) (towerStabiliserGroup_holds₇_atEveryPrime hI)))

theorem towerFieldIsUnionOfCurveFields_holds₇_atEveryPrime (hI : InAtEveryPrime p) : TowerFieldIsUnionOfCurveFieldsAtEveryPrime p :=
  T2.t2_T2_atEveryPrime hI (limitPointProperties_holds₆_atEveryPrime hI) (towerStabiliserGroup_holds₇_atEveryPrime hI)

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower

end
