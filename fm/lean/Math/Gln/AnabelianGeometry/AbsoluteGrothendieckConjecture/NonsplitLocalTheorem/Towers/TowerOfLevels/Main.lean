import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.DiagonalLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.LevelZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Transports
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.ClusterShift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Freeness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Decomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.ProcyclicStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FinitelyManyCentres
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FamilyExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FormDetection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.ClassBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.RamifiedPlacesFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.StableChainsExist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.SecondTowerProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.TowerExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.NormalisedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.CuspAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.PointsOfTheCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.ApproximantHyperplanes

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds₁₂ (hI : In p) : WeightZeroOneDecomposition p :=
  Dc.weightZeroOneDecomposition_of_In hI
theorem levelMatricesCocycle_holds₁₀ (hI : In p) : LevelMatricesCocycle p :=
  Nl.levelMatricesCocycle_of_In hI
theorem stableStepChainsExist_holds₇ (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_holds₁₁ (hI : In p) : ApproximantFamilyExists p :=
  Fm.approximantFamilyExists_of_In hI
theorem ancestorLimitsBaseLevel_holds₇ (hI : In p) : AncestorLimitsBaseLevel p :=
  Cl.cl_B0 hI (weightZeroOneDecomposition_holds₁₂ hI)
theorem pairsPermuteClasses_holds₁₂ (hI : In p) : PairsPermuteClasses p :=
  Cl.pairsPermuteClasses_of_In hI
theorem limitPointProperties_holds₈ (hI : In p) : LimitPointProperties p :=
  Yy.limitPointProperties_of_ancestorLimits hI (weightZeroOneDecomposition_holds₁₂ hI) (levelMatricesCocycle_holds₁₀ hI) (ancestorLimitsBaseLevel_holds₇ hI)
theorem visibleClassSumOnChains_holds₇ (hI : In p) : VisibleClassSumOnChains p :=
  Tt.tt_TT hI (ancestorLimitsBaseLevel_holds₇ hI) (limitPointProperties_holds₈ hI)
theorem orbitCountBound_holds₁₄ (hI : In p) : OrbitCountBound p :=
  Cn.orbitCountBound_of_pairsPermute hI (levelMatricesCocycle_holds₁₀ hI) (pairsPermuteClasses_holds₁₂ hI) (ancestorLimitsBaseLevel_holds₇ hI)
theorem freeness_holds₁₀ (hI : In p) : FreenessStatement p :=
  Cn.freeness_of_limitSubgroupInProcyclic₉ hI (levelMatricesCocycle_holds₁₀ hI) (pairsPermuteClasses_holds₁₂ hI) (ancestorLimitsBaseLevel_holds₇ hI) (limitPointProperties_holds₈ hI)
    (Ee.limitSubgroupInProcyclic_holds₄ hI (levelMatricesCocycle_holds₁₀ hI) (approximantFamilyExists_holds₁₁ hI) (ancestorLimitsBaseLevel_holds₇ hI))
theorem towerProperty_holds₁₁ (hI : In p) : TowerProperty p :=
  To.to_Tow hI (approximantFamilyExists_holds₁₁ hI) (limitPointProperties_holds₈ hI) (orbitCountBound_holds₁₄ hI)
theorem cuspCondition_holds₆ (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds₈ (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_orbitCountBound₆ hI (limitPointProperties_holds₈ hI) (levelMatricesCocycle_holds₁₀ hI) (orbitCountBound_holds₁₄ hI)
theorem towerPointProperty_holds (hI : In p) : TowerPointProperty p :=
  Pp.towerPointProperty_of_orbitCountBound hI (weightZeroOneDecomposition_holds₁₂ hI) (levelMatricesCocycle_holds₁₀ hI) (pairsPermuteClasses_holds₁₂ hI) (ancestorLimitsBaseLevel_holds₇ hI) (limitPointProperties_holds₈ hI) (orbitCountBound_holds₁₄ hI) (towerStabiliserGroup_holds₈ hI)
theorem branchPointsFinite_holds₄ (hI : In p) : RamificationLocusFinite p :=
  Rm.branchPointsFinite_of_ramifiedCentresFinite₂ hI (Fi.ramifiedCentresFinite_of_bound hI (limitPointProperties_holds₈ hI) (Bp.levelCurveFormBound_of_limitPoint hI (limitPointProperties_holds₈ hI) (towerStabiliserGroup_holds₈ hI)))
theorem towerFieldIsUnionOfCurveFields_holds₉ (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  T2.t2_T2 hI (limitPointProperties_holds₈ hI) (towerStabiliserGroup_holds₈ hI)

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower
end
