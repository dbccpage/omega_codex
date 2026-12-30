import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.TowerFromParts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.ConjugateTowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.LatticeSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.OpenStabiliserGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.ClosedSurfaceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LocalTheoremGenusZero

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]
variable {p}

theorem tower_hypotheses_of_points_atEveryPrime (h : ClassHypotheses₃AtEveryPrime p) (hP : SectionGivesBlock₂AtEveryPrime p) : TowerFormsPoints.InAtEveryPrime p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts_atEveryPrime p).towerFormsPoints_hypotheses_hold
  { ex := h.ex, hy := o.hy, fn := o.fn, cl := h.cl, pt := hP, ax := o.ax, res := o.res, ker := o.ker, gi := o.gi
    gal := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal_atEveryPrime p, om := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om_atEveryPrime p, h1 := o.h1, o1 := o.o1
    pnt := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt_atEveryPrime p, conj := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Conj_atEveryPrime p }

theorem top_C3_atEveryPrime (h : ClassHypotheses₃AtEveryPrime p) (hP : SectionGivesBlock₂AtEveryPrime p) : TowerFormsPoints.AlgebraicFormsSpanAtEveryPrime p ∧ TowerFormsPoints.GeneratorsOpenStabiliserAtEveryPrime p ∧ TowerFormsPoints.HyperplanePointGivesBlockAtEveryPrime p :=
  have i := tower_hypotheses_of_points_atEveryPrime h hP
  ⟨TowerFormsPoints.CU.algebraicFormsSpan_holds₆_atEveryPrime p i, TowerFormsPoints.PT.pt_Gens_atEveryPrime p i, TowerFormsPoints.KY.hyperplanePointGivesClass_holds₂_atEveryPrime i (TowerFormsPoints.CU.algebraicFormsSpan_holds₆_atEveryPrime p i) (TowerFormsPoints.PT.pt_Gens_atEveryPrime p i)⟩

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
