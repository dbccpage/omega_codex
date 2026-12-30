import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.DiagonalLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.ClassesAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.TransportChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ChainStabilisers.OpenNeighbourhoods
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ChainStabilisers.ProcyclicTrivial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Decomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ChainStabilisers.Procyclic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.FamilyExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.FormDetection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ClassVanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.StableChainExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.WeightOneGeneration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.NormalisedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.IndexBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.CurvePoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ClassVanishing.WeightZeroForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LimitForm.Hyperplanes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₅ (hI : In p) : WeightZeroOneDecomposition p :=
  Dc.weightZeroOneDecomposition_of_in hI
theorem levelMatricesCocycle_holds₃ (hI : In p) : LevelMatricesCocycle p :=
  Nl.levelMatricesCocycle_of_in hI
theorem stableStepChainsExist_holds₃ (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_holds₄ (hI : In p) : ApproximantFamilyExists p :=
  Fm.approximantFamilyExists_of_in hI
theorem ancestorLimitsBaseLevel_holds₃ (hI : In p) : AncestorLimitsBaseLevel p :=
  Cl.cl_B0 hI (weightZeroOneDecomposition_holds₅ hI)
theorem pairsPermuteClasses_holds₅ (hI : In p) : PairsPermuteClasses p :=
  Cl.pairsPermuteClasses_holds₄ hI
theorem limitPointProperties_holds₃ (hI : In p) : LimitPointProperties p :=
  Yy.limitPointProperties_of_ancestorLimitsBaseLevel₂ hI (weightZeroOneDecomposition_holds₅ hI) (levelMatricesCocycle_holds₃ hI) (ancestorLimitsBaseLevel_holds₃ hI)
theorem visibleClassSumOnChains_holds₃ (hI : In p) : VisibleClassSumOnChains p :=
  Tt.tt_TT hI (ancestorLimitsBaseLevel_holds₃ hI) (limitPointProperties_holds₃ hI)
theorem orbitCountBound_holds₈ (hI : In p) : OrbitCountBound p :=
  Cn.orbitCountBound_of_ancestorLimitsBaseLevel hI (levelMatricesCocycle_holds₃ hI) (pairsPermuteClasses_holds₅ hI) (ancestorLimitsBaseLevel_holds₃ hI)
theorem levelTower_freeness_holds (hI : In p) : FreenessStatement p :=
  Cn.freeness_of_limitSubgroupInProcyclic₂ hI (levelMatricesCocycle_holds₃ hI) (pairsPermuteClasses_holds₅ hI) (ancestorLimitsBaseLevel_holds₃ hI) (limitPointProperties_holds₃ hI)
    (Ee.limitSubgroupInProcyclic_of_ancestorLimitsBaseLevel hI (levelMatricesCocycle_holds₃ hI) (approximantFamilyExists_holds₄ hI) (ancestorLimitsBaseLevel_holds₃ hI))
theorem levelTower_towerProperty_holds (hI : In p) : TowerProperty p :=
  To.to_Tow hI (approximantFamilyExists_holds₄ hI) (limitPointProperties_holds₃ hI) (orbitCountBound_holds₈ hI)
theorem levelTower_cuspCondition_holds (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds₃ (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_orbitCountBound₂ hI (limitPointProperties_holds₃ hI) (levelMatricesCocycle_holds₃ hI) (orbitCountBound_holds₈ hI)
theorem towerClassVanishing_holds (hI : In p) : TowerClassVanishing p :=
  Pp.towerClassVanishing_of_towerStabiliserGroup hI (weightZeroOneDecomposition_holds₅ hI) (levelMatricesCocycle_holds₃ hI) (pairsPermuteClasses_holds₅ hI) (ancestorLimitsBaseLevel_holds₃ hI) (limitPointProperties_holds₃ hI) (orbitCountBound_holds₈ hI) (towerStabiliserGroup_holds₃ hI)
theorem towerFieldIsUnionOfCurveFields_holds₃ (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  T2.t2_T2 hI (limitPointProperties_holds₃ hI) (towerStabiliserGroup_holds₃ hI)

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower
end
