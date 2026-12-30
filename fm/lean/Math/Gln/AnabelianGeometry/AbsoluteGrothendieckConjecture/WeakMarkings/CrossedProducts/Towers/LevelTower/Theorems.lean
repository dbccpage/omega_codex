import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.DiagonalCoordinateBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.LevelZeroClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.TransportChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ClusterShift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FreeAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.Decomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ProcyclicStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FinitelyManyCentres
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FamilyExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FormDetection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.EtaBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.Ramification
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.StableChainExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.TowerGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.NormalisedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.TowerGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.CurvePointsInTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ApproximantHyperplanes

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₁₀ (hI : In p) : WeightZeroOneDecomposition p :=
  Dc.weightZeroOneDecomposition_of_inputs₂ hI
theorem levelMatricesCocycle_holds₈ (hI : In p) : LevelMatricesCocycle p :=
  Nl.levelMatricesCocycle_of_inputs₃ hI
theorem stableStepChainsExist_holds₆ (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_holds₉ (hI : In p) : ApproximantFamilyExists p :=
  Fm.approximantFamilyExists_of_inputs₂ hI
theorem ancestorLimitsBaseLevel_holds₆ (hI : In p) : AncestorLimitsBaseLevel p :=
  Cl.cl_B0 hI (weightZeroOneDecomposition_holds₁₀ hI)
theorem pairsPermuteClasses_holds₁₀ (hI : In p) : PairsPermuteClasses p :=
  Cl.pairsPermuteClasses_of_inputs₂ hI
theorem limitPointProperties_holds₆ (hI : In p) : LimitPointProperties p :=
  Yy.limitPointProperties_of_ancestorLimitsBaseLevel₅ hI (weightZeroOneDecomposition_holds₁₀ hI) (levelMatricesCocycle_holds₈ hI) (ancestorLimitsBaseLevel_holds₆ hI)
theorem visibleClassSumOnChains_holds₆ (hI : In p) : VisibleClassSumOnChains p :=
  Tt.tt_TT hI (ancestorLimitsBaseLevel_holds₆ hI) (limitPointProperties_holds₆ hI)
theorem orbitCountBound_holds₁₂ (hI : In p) : OrbitCountBound p :=
  Cn.orbitCountBound_of_cocycle hI (levelMatricesCocycle_holds₈ hI) (pairsPermuteClasses_holds₁₀ hI) (ancestorLimitsBaseLevel_holds₆ hI)
theorem freeness_holds₉ (hI : In p) : FreenessStatement p :=
  Cn.freeness_of_limitSubgroupInProcyclic₆ hI (levelMatricesCocycle_holds₈ hI) (pairsPermuteClasses_holds₁₀ hI) (ancestorLimitsBaseLevel_holds₆ hI) (limitPointProperties_holds₆ hI)
    (Ee.limitSubgroupInProcyclic_of_cocycle hI (levelMatricesCocycle_holds₈ hI) (approximantFamilyExists_holds₉ hI) (ancestorLimitsBaseLevel_holds₆ hI))
theorem towerProperty_holds₁₀ (hI : In p) : TowerProperty p :=
  To.to_Tow hI (approximantFamilyExists_holds₉ hI) (limitPointProperties_holds₆ hI) (orbitCountBound_holds₁₂ hI)
theorem cuspCondition_holds₄ (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds₇ (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_limitPointProperties hI (limitPointProperties_holds₆ hI) (levelMatricesCocycle_holds₈ hI) (orbitCountBound_holds₁₂ hI)
theorem etaBoundProperty_holds (hI : In p) : EtaBoundProperty p :=
  Pp.etaBoundProperty_of_orbitCountBound hI (weightZeroOneDecomposition_holds₁₀ hI) (levelMatricesCocycle_holds₈ hI) (pairsPermuteClasses_holds₁₀ hI) (ancestorLimitsBaseLevel_holds₆ hI) (limitPointProperties_holds₆ hI) (orbitCountBound_holds₁₂ hI) (towerStabiliserGroup_holds₇ hI)
theorem branchPointsFinite_holds₃ (hI : In p) : RamificationLocusFinite p :=
  Rm.branchPointsFinite_of_ramifiedCentresFinite hI (Fi.ramifiedCentresFinite_of_form_bound hI (limitPointProperties_holds₆ hI) (Bp.diagonal_coordinate_bound₂ hI (limitPointProperties_holds₆ hI) (towerStabiliserGroup_holds₇ hI)))
theorem towerFieldIsUnionOfCurveFields_holds₇ (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  T2.t2_T2 hI (limitPointProperties_holds₆ hI) (towerStabiliserGroup_holds₇ hI)

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower
end
