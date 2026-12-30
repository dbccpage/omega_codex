import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.EtaLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.ClassesAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.TransportChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.StabiliserNeighbourhood
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.FreeChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.FormRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.ProcyclicStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.FamilyExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.StableChainsExist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.WeightOneGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.NormalisedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.DecompositionIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.CurvePoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.WeightZeroForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.LimitForm.ApproximantHyperplanes

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem tower_weightZeroOneDecomposition (hI : In p) : WeightZeroOneDecomposition p :=
  Dc.weightZeroOneDecomposition_holds₆ hI
theorem tower_levelMatricesCocycle (hI : In p) : LevelMatricesCocycle p :=
  Nl.levelMatricesCocycle_holds₄ hI
theorem tower_stableStepChainsExist (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem tower_approximantFamilyExists (hI : In p) : ApproximantFamilyExists p :=
  Fm.approximantFamilyExists_holds₅ hI
theorem tower_ancestorLimitsBaseLevel (hI : In p) : AncestorLimitsBaseLevel p :=
  Cl.cl_B0 hI (tower_weightZeroOneDecomposition hI)
theorem tower_pairsPermuteClasses (hI : In p) : PairsPermuteClasses p :=
  Cl.pairsPermuteClasses_holds₆ hI
theorem tower_limitPointProperties (hI : In p) : LimitPointProperties p :=
  Yy.limitPointProperties_of_ancestorLimitsBaseLevel₃ hI (tower_weightZeroOneDecomposition hI) (tower_levelMatricesCocycle hI) (tower_ancestorLimitsBaseLevel hI)
theorem tower_visibleClassSumOnChains (hI : In p) : VisibleClassSumOnChains p :=
  Tt.tt_TT hI (tower_ancestorLimitsBaseLevel hI) (tower_limitPointProperties hI)
theorem tower_orbitCountBound (hI : In p) : OrbitCountBound p :=
  Cn.orbitCountBound_of_ancestorLimitsBaseLevel₂ hI (tower_levelMatricesCocycle hI) (tower_pairsPermuteClasses hI) (tower_ancestorLimitsBaseLevel hI)
theorem tower_freeness (hI : In p) : FreenessStatement p :=
  Cn.freeness_of_limitSubgroupInProcyclic₃ hI (tower_levelMatricesCocycle hI) (tower_pairsPermuteClasses hI) (tower_ancestorLimitsBaseLevel hI) (tower_limitPointProperties hI)
    (Ee.limitSubgroupInProcyclic_of_ancestorLimitsBaseLevel₂ hI (tower_levelMatricesCocycle hI) (tower_approximantFamilyExists hI) (tower_ancestorLimitsBaseLevel hI))
theorem towerProperty_of_inputs₂ (hI : In p) : TowerProperty p :=
  To.to_Tow hI (tower_approximantFamilyExists hI) (tower_limitPointProperties hI) (tower_orbitCountBound hI)
theorem tower_cuspCondition (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds₄ (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_orbitCountBound₃ hI (tower_limitPointProperties hI) (tower_levelMatricesCocycle hI) (tower_orbitCountBound hI)
theorem towerPersistence_holds (hI : In p) : TowerPersistence p :=
  Pp.towerPersistence_of_towerStabiliserGroup hI (tower_weightZeroOneDecomposition hI) (tower_levelMatricesCocycle hI) (tower_pairsPermuteClasses hI) (tower_ancestorLimitsBaseLevel hI) (tower_limitPointProperties hI) (tower_orbitCountBound hI) (towerStabiliserGroup_holds₄ hI)
theorem towerFieldIsUnionOfCurveFields_holds₄ (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  T2.t2_T2 hI (tower_limitPointProperties hI) (towerStabiliserGroup_holds₄ hI)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
end
