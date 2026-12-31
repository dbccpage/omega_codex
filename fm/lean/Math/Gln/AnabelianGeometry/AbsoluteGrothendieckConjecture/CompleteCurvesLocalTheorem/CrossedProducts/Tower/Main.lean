import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.EtaLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.ClassesAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.TransportChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Stabilisers.StabiliserNeighbourhood
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Stabilisers.FreeChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.FormRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Stabilisers.ProcyclicStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.FamilyExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.DetectingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Persistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.StableChainsExist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.WeightOneGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.NormalisedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.DecompositionIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.CurvePoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Persistence.WeightZeroForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ApproximantHyperplanes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₈ (hI : In p) : WeightZeroOneDecomposition p :=
  Dc.weightZeroOneDecomposition_holds₇ hI
theorem levelMatricesCocycle_holds₆ (hI : In p) : LevelMatricesCocycle p :=
  Nl.levelMatricesCocycle_holds₅ hI
theorem stableStepChainsExist_holds₄ (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_holds₇ (hI : In p) : ApproximantFamilyExists p :=
  Fm.approximantFamilyExists_holds₆ hI
theorem ancestorLimitsBaseLevel_holds₄ (hI : In p) : AncestorLimitsBaseLevel p :=
  Cl.cl_B0 hI (weightZeroOneDecomposition_holds₈ hI)
theorem pairsPermuteClasses_holds₈ (hI : In p) : PairsPermuteClasses p :=
  Cl.pairsPermuteClasses_holds₇ hI
theorem limitPointProperties_holds₄ (hI : In p) : LimitPointProperties p :=
  Yy.limitPointProperties_of_hypotheses hI (weightZeroOneDecomposition_holds₈ hI) (levelMatricesCocycle_holds₆ hI) (ancestorLimitsBaseLevel_holds₄ hI)
theorem visibleClassSumOnChains_holds₄ (hI : In p) : VisibleClassSumOnChains p :=
  Tt.tt_TT hI (ancestorLimitsBaseLevel_holds₄ hI) (limitPointProperties_holds₄ hI)
theorem orbitCountBound_holds₁₀ (hI : In p) : OrbitCountBound p :=
  Cn.orbitCountBound_holds₉ hI (levelMatricesCocycle_holds₆ hI) (pairsPermuteClasses_holds₈ hI) (ancestorLimitsBaseLevel_holds₄ hI)
theorem freeness_holds₇ (hI : In p) : FreenessStatement p :=
  Cn.freeness_of_limitSubgroupInProcyclic₄ hI (levelMatricesCocycle_holds₆ hI) (pairsPermuteClasses_holds₈ hI) (ancestorLimitsBaseLevel_holds₄ hI) (limitPointProperties_holds₄ hI)
    (Ee.limitSubgroupInProcyclic_of_large_depth hI (levelMatricesCocycle_holds₆ hI) (approximantFamilyExists_holds₇ hI) (ancestorLimitsBaseLevel_holds₄ hI))
theorem towerProperty_holds₈ (hI : In p) : TowerProperty p :=
  To.to_Tow hI (approximantFamilyExists_holds₇ hI) (limitPointProperties_holds₄ hI) (orbitCountBound_holds₁₀ hI)
theorem cuspCondition_holds₂ (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds₅ (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_limitPoints hI (limitPointProperties_holds₄ hI) (levelMatricesCocycle_holds₆ hI) (orbitCountBound_holds₁₀ hI)
theorem crossedTowerPersistence_holds (hI : In p) : CrossedTowerPersistence p :=
  Pp.crossedTowerPersistence_of_hypotheses hI (weightZeroOneDecomposition_holds₈ hI) (levelMatricesCocycle_holds₆ hI) (pairsPermuteClasses_holds₈ hI) (ancestorLimitsBaseLevel_holds₄ hI) (limitPointProperties_holds₄ hI) (orbitCountBound_holds₁₀ hI) (towerStabiliserGroup_holds₅ hI)
theorem towerFieldIsUnionOfCurveFields_holds₅ (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  T2.t2_T2 hI (limitPointProperties_holds₄ hI) (towerStabiliserGroup_holds₅ hI)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower
end
