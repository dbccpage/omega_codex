import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.DiagonalLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.ClassesAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.ChainsOfTransports
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.StabiliserNeighbourhood
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.ProcyclicTrivial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.FormRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.ProcyclicStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.FamilyExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.FormDetection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Persistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.StableChainExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Towers.WeightGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Towers.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Towers.PointLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Towers.NormalisedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Towers.SubgroupIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Towers.CurvePoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Persistence.EquivariantForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.LimitForm.ApproximantHyperplanes

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₄ (hI : In p) : WeightZeroOneDecomposition p :=
  Dc.weightZeroOneDecomposition_holds₃ hI
theorem levelMatricesCocycle_holds₂ (hI : In p) : LevelMatricesCocycle p :=
  Nl.levelMatricesCocycle_of_inputs hI
theorem stableStepChainsExist_holds₂ (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_holds₃ (hI : In p) : ApproximantFamilyExists p :=
  Fm.approximantFamilyExists_holds₂ hI
theorem ancestorLimitsBaseLevel_holds₂ (hI : In p) : AncestorLimitsBaseLevel p :=
  Cl.cl_B0 hI (weightZeroOneDecomposition_holds₄ hI)
theorem pairsPermuteClasses_holds₃ (hI : In p) : PairsPermuteClasses p :=
  Cl.pairsPermuteClasses_holds₂ hI
theorem limitPointProperties_holds₂ (hI : In p) : LimitPointProperties p :=
  Yy.limitPointProperties_of_ancestorLimitsBaseLevel hI (weightZeroOneDecomposition_holds₄ hI) (levelMatricesCocycle_holds₂ hI) (ancestorLimitsBaseLevel_holds₂ hI)
theorem visibleClassSumOnChains_holds₂ (hI : In p) : VisibleClassSumOnChains p :=
  Tt.tt_TT hI (ancestorLimitsBaseLevel_holds₂ hI) (limitPointProperties_holds₂ hI)
theorem orbitCountBound_holds₇ (hI : In p) : OrbitCountBound p :=
  Cn.orbitCountBound_holds₆ hI (levelMatricesCocycle_holds₂ hI) (pairsPermuteClasses_holds₃ hI) (ancestorLimitsBaseLevel_holds₂ hI)
theorem freeness_holds₆ (hI : In p) : FreenessStatement p :=
  Cn.freeness_of_limitSubgroupInProcyclic hI (levelMatricesCocycle_holds₂ hI) (pairsPermuteClasses_holds₃ hI) (ancestorLimitsBaseLevel_holds₂ hI) (limitPointProperties_holds₂ hI)
    (Ee.limitSubgroupInProcyclic_holds hI (levelMatricesCocycle_holds₂ hI) (approximantFamilyExists_holds₃ hI) (ancestorLimitsBaseLevel_holds₂ hI))
theorem towerProperty_of_inputs (hI : In p) : TowerProperty p :=
  To.to_Tow hI (approximantFamilyExists_holds₃ hI) (limitPointProperties_holds₂ hI) (orbitCountBound_holds₇ hI)
theorem cuspCondition_holds (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds₂ (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_orbitCountBound hI (limitPointProperties_holds₂ hI) (levelMatricesCocycle_holds₂ hI) (orbitCountBound_holds₇ hI)
theorem persistenceProperty_holds (hI : In p) : PersistenceProperty p :=
  Pp.persistenceProperty_of_limitPointProperties hI (weightZeroOneDecomposition_holds₄ hI) (levelMatricesCocycle_holds₂ hI) (pairsPermuteClasses_holds₃ hI) (ancestorLimitsBaseLevel_holds₂ hI) (limitPointProperties_holds₂ hI) (orbitCountBound_holds₇ hI) (towerStabiliserGroup_holds₂ hI)
theorem towerFieldIsUnionOfCurveFields_holds₂ (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  T2.t2_T2 hI (limitPointProperties_holds₂ hI) (towerStabiliserGroup_holds₂ hI)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower
end
