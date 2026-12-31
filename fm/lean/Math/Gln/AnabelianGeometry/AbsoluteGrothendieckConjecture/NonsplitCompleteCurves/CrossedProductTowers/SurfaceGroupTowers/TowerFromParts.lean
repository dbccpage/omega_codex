import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.GaussPoint.Lattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.GaussPoint.FormPullbackTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.GaussPoint.OpenStabiliserGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupTowers.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupTowers.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.ConjugateTowers

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem tower_hypotheses_of_points (h : SurfaceClassHypotheses p) (hP : SectionGivesBlock p) : TowerFormsPoints.In p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts p).towerFormsPoints_hypotheses_hold
  { ex := h.ex, hy := o.hy, fn := o.fn, cl := h.cl, pt := hP, ax := o.ax, res := o.res, ker := o.ker, gi := o.gi
    gal := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p, om := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om p, h1 := o.h1, o1 := o.o1
    pnt := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt p, conj := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Conj p }
theorem top_C3 (h : SurfaceClassHypotheses p) (hP : SectionGivesBlock p) : TowerFormsPoints.AlgebraicFormsSpan p ∧ TowerFormsPoints.GeneratorsOpenStabiliser p ∧ TowerFormsPoints.HyperplanePointGivesBlock p :=
  have i := tower_hypotheses_of_points h hP
  ⟨TowerFormsPoints.CU.algebraicFormsSpan_holds₄ p i, TowerFormsPoints.PT.pt_Gens p i, TowerFormsPoints.KY.hyperplanePointGivesClass_of_formsSpan i (TowerFormsPoints.CU.algebraicFormsSpan_holds₄ p i) (TowerFormsPoints.PT.pt_Gens p i)⟩

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem
