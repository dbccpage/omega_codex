import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.TransportChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Stabilisers.FreeChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Stabilisers.ProcyclicStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.FamilyExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Persistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.StableChainsExist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.WeightOneGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.CurvePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ApproximantHyperplanes

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₈_atEveryPrime (hI : InAtEveryPrime p) : WeightZeroOneDecompositionAtEveryPrime p :=
  Dc.weightZeroOneDecomposition_holds₇_atEveryPrime hI

theorem levelMatricesCocycle_holds₆_atEveryPrime (hI : InAtEveryPrime p) : LevelMatricesCocycleAtEveryPrime p :=
  Nl.levelMatricesCocycle_holds₅_atEveryPrime hI

theorem stableStepChainsExist_holds₄_atEveryPrime (hI : InAtEveryPrime p) : StableStepChainsExistAtEveryPrime p :=
  ScAtEveryPrime.sc_ScEx hI

theorem approximantFamilyExists_holds₇_atEveryPrime (hI : InAtEveryPrime p) : ApproximantFamilyExistsAtEveryPrime p :=
  Fm.approximantFamilyExists_holds₆_atEveryPrime hI

theorem ancestorLimitsBaseLevel_holds₄_atEveryPrime (hI : InAtEveryPrime p) : AncestorLimitsBaseLevelAtEveryPrime p :=
  Cl.cl_B0_atEveryPrime hI (weightZeroOneDecomposition_holds₈_atEveryPrime hI)

theorem pairsPermuteClasses_holds₈_atEveryPrime (hI : InAtEveryPrime p) : PairsPermuteClassesAtEveryPrime p :=
  Cl.pairsPermuteClasses_holds₇_atEveryPrime hI

theorem limitPointProperties_holds₄_atEveryPrime (hI : InAtEveryPrime p) : LimitPointPropertiesAtEveryPrime p :=
  Yy.limitPointProperties_of_hypotheses_atEveryPrime hI (weightZeroOneDecomposition_holds₈_atEveryPrime hI) (levelMatricesCocycle_holds₆_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₄_atEveryPrime hI)

theorem visibleClassSumOnChains_holds₄_atEveryPrime (hI : InAtEveryPrime p) : VisibleClassSumOnChainsAtEveryPrime p :=
  Tt.tt_TT_atEveryPrime hI (ancestorLimitsBaseLevel_holds₄_atEveryPrime hI) (limitPointProperties_holds₄_atEveryPrime hI)

theorem orbitCountBound_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : OrbitCountBoundAtEveryPrime p :=
  Cn.orbitCountBound_holds₉_atEveryPrime hI (levelMatricesCocycle_holds₆_atEveryPrime hI) (pairsPermuteClasses_holds₈_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₄_atEveryPrime hI)

theorem freeness_holds₇_atEveryPrime (hI : InAtEveryPrime p) : FreenessStatementAtEveryPrime p :=
  Cn.freeness_of_limitSubgroupInProcyclic₄_atEveryPrime hI (levelMatricesCocycle_holds₆_atEveryPrime hI) (pairsPermuteClasses_holds₈_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₄_atEveryPrime hI) (limitPointProperties_holds₄_atEveryPrime hI)
    (Ee.limitSubgroupInProcyclic_of_large_depth_atEveryPrime hI (levelMatricesCocycle_holds₆_atEveryPrime hI) (approximantFamilyExists_holds₇_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₄_atEveryPrime hI))

theorem towerProperty_holds₈_atEveryPrime (hI : InAtEveryPrime p) : TowerPropertyAtEveryPrime p :=
  To.to_Tow_atEveryPrime hI (approximantFamilyExists_holds₇_atEveryPrime hI) (limitPointProperties_holds₄_atEveryPrime hI) (orbitCountBound_holds₁₀_atEveryPrime hI)

theorem cuspCondition_holds₂_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p :=
  Tw.tw_Cusp_atEveryPrime hI

theorem towerStabiliserGroup_holds₅_atEveryPrime (hI : InAtEveryPrime p) : TowerStabiliserGroupAtEveryPrime p :=
  Tw.towerStabiliserGroup_of_limitPoints_atEveryPrime hI (limitPointProperties_holds₄_atEveryPrime hI) (levelMatricesCocycle_holds₆_atEveryPrime hI) (orbitCountBound_holds₁₀_atEveryPrime hI)

theorem crossedTowerPersistence_holds_atEveryPrime (hI : InAtEveryPrime p) : CrossedTowerPersistenceAtEveryPrime p :=
  Pp.crossedTowerPersistence_of_hypotheses_atEveryPrime hI (weightZeroOneDecomposition_holds₈_atEveryPrime hI) (levelMatricesCocycle_holds₆_atEveryPrime hI) (pairsPermuteClasses_holds₈_atEveryPrime hI) (ancestorLimitsBaseLevel_holds₄_atEveryPrime hI) (limitPointProperties_holds₄_atEveryPrime hI) (orbitCountBound_holds₁₀_atEveryPrime hI) (towerStabiliserGroup_holds₅_atEveryPrime hI)

theorem towerFieldIsUnionOfCurveFields_holds₅_atEveryPrime (hI : InAtEveryPrime p) : TowerFieldIsUnionOfCurveFieldsAtEveryPrime p :=
  T2.t2_T2_atEveryPrime hI (limitPointProperties_holds₄_atEveryPrime hI) (towerStabiliserGroup_holds₅_atEveryPrime hI)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower

end
