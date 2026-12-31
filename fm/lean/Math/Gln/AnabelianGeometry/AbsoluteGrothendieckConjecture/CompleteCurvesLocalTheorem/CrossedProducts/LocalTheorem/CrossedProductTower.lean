import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.AlgebraicPointsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.StepExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.ArithmeticSymmetries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.TowerFromParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.PointsAtClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LocalTheorem.FromTowers

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
variable (p : ℕ) [Fact p.Prime]

structure Out : Prop where
  cof : Q.L0.CofinalityStatement p
  r1 : Q.L0.LevelEtaRankOne p
  ab : Q.AnyGenusAbelChow.AbelRelationAnyGenus p
  chow : Q.AnyGenusAbelChow.ChowFormAnyGenus p
  vis : Q.W80.EveryPointVisible p
  n3 : Q.LevelTower.SmallSubgroupCleanQuotientRankGeThree p
  rank : Q.TowerFormsPoints.RankFormula p
  pt : Q.L0.SectionGivesBlock₂ p
  hii : Q.SurfaceWeightOneVector p

variable {p} (I : Q.ClassHypotheses₂ p)
include I

theorem x_Ex : ClosedSurfaceGroupGalois.L0.CrossedGroupDataExist p :=
  have h := I.ex
  ⟨h.1, h.2.1, h.2.2.1, fun X => ⟨(h.2.2.2 X).1, (h.2.2.2 X).2.1, fun M => ⟨((h.2.2.2 X).2.2 M).1,
    ((h.2.2.2 X).2.2 M).2.1, fun A hF => ClosedSurfaceGroupGalois.WeightOneForms₂.exists_algebraic_point₂ A h.2.1 M ((h.2.2.2 X).2.2 M).2.1 hF,
    ((h.2.2.2 X).2.2 M).2.2.2⟩⟩⟩
theorem x_Pair : ClosedSurfaceGroupGalois.L0.TransportsAndPairsExist p :=
  ⟨I.pair.1, fun X M => ⟨(I.pair.2 X M).1,
    fun A v σ hF hN => ClosedSurfaceGroupGalois.TransportRankOne.Pair.exists_arithmetic_symmetry₂ X M A v σ hF hN, (I.pair.2 X M).2.2⟩⟩
theorem x_StepEx : ClosedSurfaceGroupGalois.L0.StepsExist p := ClosedSurfaceGroupGalois.W72.stepsExist_of_transportsAndPairsExist₃ p (x_Ex I) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (x_Pair I)
theorem x_Inp : CompleteCurveLocalTheorem.ClassHypotheses₃ p := { I with ex := x_Ex I, stepEx := x_StepEx I, pair := x_Pair I }

variable (O : Out p)
include O

theorem visibleClassFromTower_branchPoint_holds : CompleteCurveLocalTheorem.CrossedTowerAuxiliary.VisibleClassFromTower p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts p).towerOfLevels_hypotheses_hold
  have h := x_Inp I
  CompleteCurveLocalTheorem.LevelTower.CrossedClassFromTower.visibleClassFromTower_holds₈
    { ex := h.ex, emb := o.emb, hy := o.hy, hyN := o.hyN, fld := o.fld, cl := h.cl, stepEx := h.stepEx
      step := h.step, nc := h.nc, tr := h.tr, pair := h.pair, cof := O.cof, r1 := O.r1, ab := O.ab
      chow := O.chow, n3 := O.n3, hi := h.hi, x2 := o.x2, gi := o.gi, w1 := DeterminantFactorization.weightOneHomClosed_holds₂ p
      hii := O.hii, pl := o.pl, link := o.link, pts := o.pts, dim := o.dim, gen := o.gen
      cpt := o.cpt, lim := o.lim, gal := SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p, om := SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om p
      pnt := SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt p, rank := O.rank, tw := o.tw, finL := o.finL }
theorem x_Tow : CrossedProductHasTower p := fun B A hN =>
  CompleteCurveLocalTheorem.tow_T (x_Inp I) (CompleteCurveLocalTheorem.tow_C (x_Inp I) O.n3 O.r1 O.vis (visibleClassFromTower_branchPoint_holds I O)) B A (genusZero_condition_of_noStableProcyclicClass B hN) hN
theorem x_Pts : CrossedProductTowerPoints p := fun B A hN =>
  have h := CompleteCurveLocalTheorem.top_C3 (x_Inp I) O.pt
  ClosedSurfaceTowers.TowerPointsAtClasses₃.pt_main (x_Ex I) I.cl
    (fun X A M z hz hF => ⟨(h.1 X A M z hz).1, fun u hu => (h.1 X A M z hz).2 u hu (Or.inl hF)⟩)
    (fun X A T M z g B U io h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨x, q, a, b, c, -⟩ := h.2.2 X A T M z g B U io h1 h2 h3 h4 h5 h6 h7
      exact ⟨x, q, a, b, c⟩) B A (genusZero_condition_of_noStableProcyclicClass B hN)
theorem localTheoremForExtension_of_towers : LocalTheoremForExtension p := localTheoremNonsplitExtension_of_towers (x_Tow I O) (x_Pts I O)
theorem localTheoremClosedSurfaceGroup_of_tower : LocalTheoremClosedSurfaceGroup p := localTheoremClosedSurfaceGroup_of_nonsplit (localTheoremForExtension_of_towers I O)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
