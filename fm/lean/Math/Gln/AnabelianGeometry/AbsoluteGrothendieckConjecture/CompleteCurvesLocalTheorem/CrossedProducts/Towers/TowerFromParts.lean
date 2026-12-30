import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.LatticeSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.OpenStabiliserGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.ClosedSurfaceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.ConjugateTowers

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem tower_hypotheses_of_points (h : ClassHypotheses₃ p) (hP : SectionGivesBlock₂ p) : TowerFormsPoints.In p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts p).towerFormsPoints_hypotheses_hold
  { ex := h.ex, hy := o.hy, fn := o.fn, cl := h.cl, pt := hP, ax := o.ax, res := o.res, ker := o.ker, gi := o.gi
    gal := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p, om := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om p, h1 := o.h1, o1 := o.o1
    pnt := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt p, conj := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Conj p }
theorem top_C3 (h : ClassHypotheses₃ p) (hP : SectionGivesBlock₂ p) : TowerFormsPoints.AlgebraicFormsSpan p ∧ TowerFormsPoints.GeneratorsOpenStabiliser p ∧ TowerFormsPoints.HyperplanePointGivesBlock p :=
  have i := tower_hypotheses_of_points h hP
  ⟨TowerFormsPoints.CU.algebraicFormsSpan_holds₆ p i, TowerFormsPoints.PT.pt_Gens p i, TowerFormsPoints.KY.hyperplanePointGivesClass_holds₂ i (TowerFormsPoints.CU.algebraicFormsSpan_holds₆ p i) (TowerFormsPoints.PT.pt_Gens p i)⟩

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
