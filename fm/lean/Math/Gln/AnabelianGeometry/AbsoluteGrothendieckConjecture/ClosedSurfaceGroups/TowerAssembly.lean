import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.LevelData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Visibility.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsFixingClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Visibility.EtaClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Generators.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Generators.OpenStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Generators.Lattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedWeightOneVectors.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EigensectionsModuloSubmodule.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.WeightZeroCycles.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem surfaceWeightOneVector_holds₂ : SurfaceWeightOneVector p := Hi.hc_main
theorem weightZeroCycleConstantClass_holds : WeightZeroCycleConstantClass₂ p := S0.weightZeroCycleConstantClass_of_eigensections p (EigensectionsModSubmodule.surfaceGroupEigensections_holds₂ p) (EigensectionsModSubmodule.minorLogDerivIndependent_holds₂ p)

variable {p}
theorem inC_of_classHypotheses (h : ClassHypotheses p) : PointsSpecialisationsForms.InC p :=
  ⟨h.ex, etaExistsUnique_holds₂ p, etaEmbeddingNaturality_holds p, etaBoundByIndex_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p, restrictionToSigmaRingHom_holds p, h.cl⟩
theorem closedFormWeightSeparation_of_classHypotheses (h : ClassHypotheses p) : W80.ClosedFormWeightSeparation p := W80.Clo.etaClosedProperty_holds p h.ex (etaExistsUnique_holds₂ p) h.cl
theorem top_Vis (h : ClassHypotheses p) (hR : LevelEtaRankOne p) (hI : W80.I_Cut p) : W80.EveryPointVisible p :=
  W80.V.visibilityProperty_holds p h.ex (etaExistsUnique_holds₂ p) h.cl hR h.step
    (W80.Clo.gaussPointAuxiliaryProperty_holds p h.ex (etaExistsUnique_holds₂ p) h.cl (etaBoundByIndex_holds p) (denseArithmeticFormsExist_holds p))
    (W80.Ps.ps_main p h.ex h.cl h.tr h.pair h.step) hI (closedFormWeightSeparation_of_classHypotheses h)
    (W80.Clo.visibilityAuxiliaryProperty_holds p h.cl hR (closedFormWeightSeparation_of_classHypotheses h) (AbsoluteGrothendieck.W80.isometryFixesDerivationKernel_holds p))
theorem abelRelationAnyGenus_of_abelRelation₂ (h : ClassHypotheses p) (hR : LevelEtaRankOne p) (h0 : AbelRelation p) : L1.AbelRelationAnyGenus p :=
  LevelTower.LevelAbelRelation.abelRelationAnyGenus_of_abelRelation (inC_of_classHypotheses h) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds p) hR h0
theorem chowFormAnyGenus_of_abelRelation₂ (h : ClassHypotheses p) (hR : LevelEtaRankOne p) (h0 : AbelRelation p) : L1.ChowFormAnyGenus p :=
  LevelTower.LevelAbelRelation.chowFormAnyGenus_of_abelRelation (inC_of_classHypotheses h) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds p) hR h0
theorem visibleClassFromTower_of_rankFormula (h : ClassHypotheses p) (hC : CofinalityStatement p) (hR : LevelEtaRankOne p) (h0 : AbelRelation p) (h3 : LevelTower.SmallSubgroupCleanQuotientRankGeThree p)
    (hk : TowerFormsPoints.RankFormula p) : TowerData₂.VisibleClassFromTower p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts p).towerOfLevels_hypotheses_hold
  LevelTower.ClassFromTower.visibleClassFromTower_holds₄
    { ex := h.ex, emb := o.emb, hy := o.hy, hyN := o.hyN, fld := o.fld, cl := h.cl, stepEx := h.stepEx
      step := h.step, nc := h.nc, tr := h.tr, pair := h.pair, cof := hC, r1 := hR, ab := abelRelationAnyGenus_of_abelRelation₂ h hR h0
      chow := chowFormAnyGenus_of_abelRelation₂ h hR h0, n3 := h3, hi := h.hi, x2 := o.x2, gi := o.gi, w1 := DeterminantFactorization.weightOneHomClosed_holds₂ p
      hii := surfaceWeightOneVector_holds₂ p, pl := o.pl, link := o.link, pts := o.pts, dim := o.dim, gen := o.gen, cpt := o.cpt
      lim := o.lim, gal := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p, om := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om p, pnt := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt p
      rank := hk, tw := o.tw, finL := o.finL }
theorem tower_hypotheses_of_points (h : ClassHypotheses p) (hP : SectionGivesBlock p) : TowerFormsPoints.In p :=
  have o := (AbsoluteGrothendieck.L0.l0_parts p).towerFormsPoints_hypotheses_hold
  { ex := h.ex, hy := o.hy, fn := o.fn, cl := h.cl, pt := hP, ax := o.ax, res := o.res, ker := o.ker, gi := o.gi
    gal := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p, om := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Om p, h1 := o.h1, o1 := o.o1
    pnt := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Pnt p, conj := ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Conj p }
theorem top_C3 (h : ClassHypotheses p) (hP : SectionGivesBlock p) : TowerFormsPoints.AlgebraicFormsSpan p ∧ TowerFormsPoints.GeneratorsOpenStabiliser p ∧ TowerFormsPoints.HyperplanePointGivesBlock p :=
  have i := tower_hypotheses_of_points h hP
  ⟨TowerFormsPoints.CU.algebraicFormsSpan_holds₃ p i, TowerFormsPoints.PT.pt_Gens p i, TowerFormsPoints.KY.hyperplanePointGivesClass_of_span₂ i (TowerFormsPoints.CU.algebraicFormsSpan_holds₃ p i) (TowerFormsPoints.PT.pt_Gens p i)⟩

end AbsoluteGrothendieck.CompleteCurveLocalTheorem
