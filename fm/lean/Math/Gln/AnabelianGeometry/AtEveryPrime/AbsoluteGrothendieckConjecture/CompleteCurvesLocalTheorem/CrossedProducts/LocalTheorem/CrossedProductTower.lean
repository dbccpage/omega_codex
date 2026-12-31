import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LocalTheorem.CrossedProductTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.AlgebraicPointsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.StepExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.ArithmeticSymmetries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LocalTheorem.FromTowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.ClassFromTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.TowerFromParts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.TowerExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.PointsAtClasses

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
variable (p : ℕ) [Fact p.Prime]

structure OutAtEveryPrime : Prop where
  cof : Q.L0.CofinalityStatementAtEveryPrime p
  r1 : Q.L0.LevelEtaRankOneAtEveryPrime p
  ab : Q.AnyGenusAbelChow.AbelRelationAnyGenusAtEveryPrime p
  chow : Q.AnyGenusAbelChow.ChowFormAnyGenusAtEveryPrime p
  vis : Q.W80.EveryPointVisibleAtEveryPrime p
  n3 : Q.LevelTower.SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime p
  rank : Q.TowerFormsPoints.RankFormulaAtEveryPrime p
  pt : Q.L0.SectionGivesBlock₂AtEveryPrime p
  hii : Q.SurfaceWeightOneVectorAtEveryPrime p
variable {p} (I : Q.ClassHypotheses₂AtEveryPrime p)
include I

theorem x_Ex_atEveryPrime : ClosedSurfaceGroupGalois.L0.CrossedGroupDataExistAtEveryPrime p :=
  have h := I.ex
  ⟨h.1, h.2.1, h.2.2.1, fun X => ⟨(h.2.2.2 X).1, (h.2.2.2 X).2.1, fun M => ⟨((h.2.2.2 X).2.2 M).1,
    ((h.2.2.2 X).2.2 M).2.1, fun A hF => ClosedSurfaceGroupGalois.WeightOneForms₂.exists_algebraic_point₂_atEveryPrime A h.2.1 M ((h.2.2.2 X).2.2 M).2.1 hF,
    ((h.2.2.2 X).2.2 M).2.2.2⟩⟩⟩

theorem x_Pair_atEveryPrime : ClosedSurfaceGroupGalois.L0.TransportsAndPairsExistAtEveryPrime p :=
  ⟨I.pair.1, fun X M => ⟨(I.pair.2 X M).1,
    fun A v σ hF hN => ClosedSurfaceGroupGalois.TransportRankOne.Pair.exists_arithmetic_symmetry₂_atEveryPrime X M A v σ hF hN, (I.pair.2 X M).2.2⟩⟩

theorem x_StepEx_atEveryPrime : ClosedSurfaceGroupGalois.L0.StepsExistAtEveryPrime p := ClosedSurfaceGroupGalois.W72.stepsExist_of_transportsAndPairsExist₃_atEveryPrime p (x_Ex_atEveryPrime I) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (x_Pair_atEveryPrime I)

theorem x_Inp_atEveryPrime : CompleteCurveLocalTheorem.ClassHypotheses₃AtEveryPrime p := { I with ex := x_Ex_atEveryPrime I, stepEx := x_StepEx_atEveryPrime I, pair := x_Pair_atEveryPrime I }
variable (O : OutAtEveryPrime p)
include O

theorem visibleClassFromTower_branchPoint_holds_atEveryPrime : CompleteCurveLocalTheorem.CrossedTowerAuxiliary.VisibleClassFromTowerAtEveryPrime p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts_atEveryPrime p).towerOfLevels_hypotheses_hold
  have h := x_Inp_atEveryPrime I
  CompleteCurveLocalTheorem.LevelTower.CrossedClassFromTower.visibleClassFromTower_holds₈_atEveryPrime
    { ex := h.ex, emb := o.emb, hy := o.hy, hyN := o.hyN, fld := o.fld, cl := h.cl, stepEx := h.stepEx
      step := h.step, nc := h.nc, tr := h.tr, pair := h.pair, cof := O.cof, r1 := O.r1, ab := O.ab
      chow := O.chow, n3 := O.n3, hi := h.hi, x2 := o.x2, gi := o.gi, w1 := DeterminantFactorization.weightOneHomClosed_holds₂_atEveryPrime p
      hii := O.hii, pl := o.pl, link := o.link, pts := o.pts, dim := o.dim, gen := o.gen
      cpt := o.cpt, lim := o.lim, gal := SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal_atEveryPrime p, om := SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om_atEveryPrime p
      pnt := SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt_atEveryPrime p, rank := O.rank, tw := o.tw, finL := o.finL }

theorem x_Tow_atEveryPrime : CrossedProductHasTowerAtEveryPrime p := fun B A hN =>
  CompleteCurveLocalTheorem.tow_T_atEveryPrime (x_Inp_atEveryPrime I) (CompleteCurveLocalTheorem.tow_C_atEveryPrime (x_Inp_atEveryPrime I) O.n3 O.r1 O.vis (visibleClassFromTower_branchPoint_holds_atEveryPrime I O)) B A (genusZero_condition_of_noStableProcyclicClass_atEveryPrime B hN) hN

theorem x_Pts_atEveryPrime : CrossedProductTowerPointsAtEveryPrime p := fun B A hN =>
  have h := CompleteCurveLocalTheorem.top_C3_atEveryPrime (x_Inp_atEveryPrime I) O.pt
  ClosedSurfaceTowers.TowerPointsAtClasses₃.pt_main_atEveryPrime (x_Ex_atEveryPrime I) I.cl
    (fun X A M z hz hF => ⟨(h.1 X A M z hz).1, fun u hu => (h.1 X A M z hz).2 u hu (Or.inl hF)⟩)
    (fun X A T M z g B U io h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨x, q, a, b, c, -⟩ := h.2.2 X A T M z g B U io h1 h2 h3 h4 h5 h6 h7
      exact ⟨x, q, a, b, c⟩) B A (genusZero_condition_of_noStableProcyclicClass_atEveryPrime B hN)

theorem localTheoremForExtension_of_towers_atEveryPrime : LocalTheoremForExtensionAtEveryPrime p := localTheoremNonsplitExtension_of_towers_atEveryPrime (x_Tow_atEveryPrime I O) (x_Pts_atEveryPrime I O)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
