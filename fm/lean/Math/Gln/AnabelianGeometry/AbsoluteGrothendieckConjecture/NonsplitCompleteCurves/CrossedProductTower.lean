import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.AlgebraicPointsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Steps.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Steps.ArithmeticSymmetries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupTowers.TowerFromParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupTowers.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.PointsOfClasses

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CrossedProductTower
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois (closedSurface_existence closedSurface_transportsAndPairsExist closedSurface_classesOfPoint)
variable (p : ℕ) [Fact p.Prime]

theorem genusZero_existence_holds : ClosedSurfaceGroupGalois.L0.BasicObjectsExist p :=
  have h := closedSurface_existence p
  ⟨h.1, h.2.1, h.2.2.1, fun X => ⟨(h.2.2.2 X).1, (h.2.2.2 X).2.1, fun M => ⟨((h.2.2.2 X).2.2 M).1,
    ((h.2.2.2 X).2.2 M).2.1, fun A hF => ClosedSurfaceGroupGalois.Ey.exists_algebraic_point_of_isFull A h.2.1 M hF, ((h.2.2.2 X).2.2 M).2.2.2⟩⟩⟩
theorem transportsAndPairsExist_holds₃ : ClosedSurfaceGroupGalois.L0.TransportsAndPairsExist p :=
  ⟨(closedSurface_transportsAndPairsExist p).1, fun X M => ⟨((closedSurface_transportsAndPairsExist p).2 X M).1,
    fun A v σ hF hN => ClosedSurfaceGroupGalois.TransportRankOne.Pair.exists_sym_eq_arithConj X M A v σ hF hN, ((closedSurface_transportsAndPairsExist p).2 X M).2.2⟩⟩
theorem genusZero_stepsExist_holds : ClosedSurfaceGroupGalois.L0.StepsExist p := ClosedSurfaceGroupGalois.W72.stepsExist_of_transportsAndPairsExist p (genusZero_existence_holds p) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (transportsAndPairsExist_holds₃ p)
theorem completeCurveLocalTheorem_inputs_hold : CompleteCurveLocalTheorem.SurfaceClassHypotheses p :=
  { AbsoluteGrothendieck.CompleteCurveLocalTheorem.classHypotheses_holds p with ex := genusZero_existence_holds p, stepEx := genusZero_stepsExist_holds p, pair := transportsAndPairsExist_holds₃ p }
theorem visibleClassFromTower_holds₆ : CompleteCurveLocalTheorem.LevelTowerDefs.VisibleClassFromTower p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts p).towerOfLevels_hypotheses_hold
  have h := completeCurveLocalTheorem_inputs_hold p
  CompleteCurveLocalTheorem.LevelTower.ClassFromTower₂.visibleClassFromTower_holds₅
    { ex := h.ex, emb := o.emb, hy := o.hy, hyN := o.hyN, fld := o.fld, cl := h.cl, stepEx := h.stepEx
      step := h.step, nc := h.nc, tr := h.tr, pair := h.pair, cof := AbsoluteGrothendieck.CompleteCurveLocalTheorem.levelChainCofinal_holds₃ p
      r1 := AbsoluteGrothendieck.CompleteCurveLocalTheorem.levelEtaRankOne_holds₃ p, ab := AbsoluteGrothendieck.CompleteCurveLocalTheorem.abelRelationAnyGenus_holds₂ p, chow := AbsoluteGrothendieck.CompleteCurveLocalTheorem.chowFormAnyGenus_holds₂ p
      n3 := AbsoluteGrothendieck.CompleteCurveLocalTheorem.smallSubgroupCleanQuotientRankThree_holds p, hi := h.hi, x2 := o.x2, gi := o.gi, w1 := DeterminantFactorization.weightOneHomClosed_holds₂ p
      hii := AbsoluteGrothendieck.CompleteCurveLocalTheorem.surfaceWeightOneVector_holds₂ p, pl := o.pl, link := o.link, pts := o.pts, dim := o.dim, gen := o.gen
      cpt := o.cpt, lim := o.lim, gal := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p, om := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om p
      pnt := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt p, rank := AbsoluteGrothendieck.CompleteCurveLocalTheorem.rankFormula_holds p, tw := o.tw, finL := o.finL }
theorem cofinalClassesFromTowers_holds₃ : CompleteCurveLocalTheorem.CofinalClassesFromTowers p :=
  CompleteCurveLocalTheorem.tow_C (completeCurveLocalTheorem_inputs_hold p) (AbsoluteGrothendieck.CompleteCurveLocalTheorem.smallSubgroupCleanQuotientRankThree_holds p) (AbsoluteGrothendieck.CompleteCurveLocalTheorem.levelEtaRankOne_holds₃ p) (AbsoluteGrothendieck.CompleteCurveLocalTheorem.everyPointVisible_holds₂ p) (visibleClassFromTower_holds₆ p)
theorem crossedProduct_towerProperty_holds : ClosedSurfaceTowers.TowerProperty p := CompleteCurveLocalTheorem.tow_T (completeCurveLocalTheorem_inputs_hold p) (cofinalClassesFromTowers_holds₃ p)
theorem classPointsExist_holds : ClosedSurfaceTowers.ClassPointsExist p := fun X A hH _ =>
  have h := CompleteCurveLocalTheorem.top_C3 (completeCurveLocalTheorem_inputs_hold p) (AbsoluteGrothendieck.CompleteCurveLocalTheorem.closed_surface_point_statement_holds p)
  ClosedSurfaceTowers.Pt.pt_main (genusZero_existence_holds p) (closedSurface_classesOfPoint p)
    (fun X A M z hz hF => ⟨(h.1 X A M z hz).1, fun u hu => (h.1 X A M z hz).2 u hu (Or.inl hF)⟩)
    (fun X A T M z g B U io h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨x, q, a, b, c, -⟩ := h.2.2 X A T M z g B U io h1 h2 h3 h4 h5 h6 h7
      exact ⟨x, q, a, b, c⟩) X A hH

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CrossedProductTower
