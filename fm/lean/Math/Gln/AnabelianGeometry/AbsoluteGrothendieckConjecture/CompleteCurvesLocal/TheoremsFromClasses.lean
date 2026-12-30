import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpennessWithWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateJetWeights

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPoint p
  span : Pt.AlgebraicFormsSpan p
  c3 : Pt.HyperplanePointGivesBlock p
  tow : TowerProperty p

theorem classPointsExist_of_inputs (h : In p) : ClassPointsExist p := fun X A hH _ => towerPointsAtClasses_classPointsOfHypotheses p h.ex h.cl h.span h.c3 X A hH
theorem localTheoremCompleteCurves_of_inputs (h : In p) : LocalTheoremCompleteCurves p := (localTheoremOfTower_holds p h.tow (UnramifiedTowerOpen.unramifiedTowerOpen_Op p) (classPointsExist_of_inputs p h)).1
theorem localTheoremAnySection_of_inputs (h : In p) : LocalTheoremAnySection p := (localTheoremOfTower_holds p h.tow (UnramifiedTowerOpen.unramifiedTowerOpen_Op p) (classPointsExist_of_inputs p h)).2.1
theorem localTheoremEquivalence_of_inputs (h : In p) : LocalTheoremEquivalence p := (localTheoremOfTower_holds p h.tow (UnramifiedTowerOpen.unramifiedTowerOpen_Op p) (classPointsExist_of_inputs p h)).2.2
theorem localTheoremWithoutWeights_of_inputs (h : In p) : LocalTheoremWithoutWeights p := LcW_of p (HodgeTateJetWeights.weightCondition_metabelianJets p) (localTheoremCompleteCurves_of_inputs p h)
theorem equivalenceWithoutWeights_of_inputs (h : In p) : EquivalenceWithoutWeights p := IffW_of p (HodgeTateJetWeights.weightCondition_metabelianJets p) (localTheoremEquivalence_of_inputs p h)

end AbsoluteGrothendieck.ClosedSurfaceTowers
