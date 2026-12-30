import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory

theorem EquivariantTuples.all_of (l : BaseFacts) (rp : EquivariantTuples.RootsDescendAlongEmbedding) (pa : EquivariantTuples.PartnersExist) (mo : EquivariantTuples.EquivarianceMonotone) (sq : EquivariantTuples.PartnerSquare) (gp : EquivariantTuples.SectionsFromFibres) (cl : EquivariantTuples.CuspLoopPartners)
    (fz : EquivariantTuples.FZ) (ws : EquivariantTuples.WeakImpliesStrongEquivariance) (q1 : EquivariantTuples.Q1) (q2 : EquivariantTuples.Q2) (e1 : EquivariantTuples.E1) (hq : EquivariantTuples.EquivarianceConclusion) (he : EquivariantTuples.GaloisActionAuxStatement) :
    EquivariantTuples.EquivarianceFacts ∧ TeichmullerClauseB ∧ InverseLimitImplication :=
  have k : EquivariantTuples.EquivarianceFacts := ⟨rp, mo, pa, sq, gp⟩
  ⟨k, hq l.b k cl fz ws l.ge l.lim q1 q2, he l.b k cl fz ws l.ge l.lim e1 q2⟩

theorem ProfiniteEndomorphisms.all_of (b : Base) (k : EquivariantTuples.EquivarianceFacts) (zc : ProfiniteEndomorphisms.GaugeChainBound) (zr : ProfiniteEndomorphisms.RestrictionAlongFieldMap) (hz : ProfiniteEndomorphisms.ZornGaugeExtension) (b1 : ProfiniteEndomorphisms.B1) (b2 : ProfiniteEndomorphisms.B2)
    (b3 : ProfiniteEndomorphisms.B3) (f1 : ProfiniteEndomorphisms.F1) (f2 : ProfiniteEndomorphisms.F2) (he : ProfiniteEndomorphisms.EndomorphismParameterChoice) : ZornStep ∧ EndomorphismStatement :=
  ⟨hz b zc zr, he b k b1 b2 b3 f1 f2⟩

theorem TowerInjectivity.all_of (b : Base) (wn : TowerInjectivity.WindingOfPointRatio) (gc : TowerInjectivity.GenerationByOpenCover) (cy : TowerInjectivity.PuncturedConvexSetLoops) (hs : TowerInjectivity.HS) (co : TowerInjectivity.LargeLoopCentraliser) (i1 : TowerInjectivity.I1)
    (i2 : TowerInjectivity.I2) (i3 : TowerInjectivity.I3) (hi : TowerInjectivity.InjectivityInduction) : TowerInjectivityStatement := hi b wn (hs b gc cy) co i1 i2 i3

open X X.D in
theorem X.D.all_of (l : BaseFacts) (k : EquivariantTuples.EquivarianceFacts) (zr : ProfiniteEndomorphisms.RestrictionAlongFieldMap) (ts : TransportedSquare) (fa : FamilyLoopConjugation) (l0 : L0) (l1 : L1) (al : StandardLiftsSimpleZeros) (mv : MoveExistenceAndForgetting)
    (sw : SingleEntryChange) (h1 : H1) (sm : TuplesGivingSameMap) (h2 : H2) (df : FamilyOfForms) (h3 : H3) (h4 : H4) (h5 : H5) : AtomicCaseStatement → InverseLimitImplication → TeichmullerClauseB → InductionStep₂ :=
  fun a =>
    have d1 := h1 l.lim al mv sw
    d4_of l.b zr h4 h5 a d1 (h2 al mv sm d1) (h3 l.b l.p3 k l.pu l.lu ts fa l0 l1 al mv df d1) l.ge

open X in
theorem atom_of (l : BaseFacts) (c : DataClosure) (f : ThreefoldGroupEmbedding) (g : FloorsStatement) (k : RulingCurveGeneration) (b : LocalModelProperties₂) (y : Y.Top) (a : ProfiniteLoopLemmas.A4) : AtomicCaseStatement := by
  obtain ⟨m, -, x3, x4, xp, x5⟩ := y ⟨l, c, g, k⟩
  exact x5 c f g b k m x3 x4 xp a

theorem final_of (l : BaseFacts) (dr : TeichmullerClauseA) (db : GrothendieckTeichmullerFact1) (ra : R.WeierstrassCoordinateProperties) (rb : R.ModularLambdaProperties) (rc : R.PillowcaseMapIsQuotient) (ro : R.UniformizationPathLifting) (re : R.UniformizationStatementA)
    (rs : R.RationalSections) (rg : R.UniformizationStatementF) (qd : TeichmullerClauseB) (el : InverseLimitImplication) (atom : X.AtomicCaseStatement) (st : X.AtomicCaseStatement → InverseLimitImplication → TeichmullerClauseB → InductionStep₂)
    (ze : ZornStep ∧ EndomorphismStatement) (ga : GaloisActionStatement ∧ JoinStep ∧ BelyiStep) (uf : FreeProfiniteGroupLemmas.OuterClassStatement) (mk : MarkingUniqueness.MarkingsDifferByInner) (m6 : MarkingUniqueness.M6) : Main ∧ MarkingUniqueness.Main' :=
  have h := main_of dr db (R.rat_of ra rb rc ro re rs rg) qd (st atom el qd) ze.1 ze.2 ga.1 ga.2.1
    (uf l.p2.uf0) ga.2.2
  ⟨h, MarkingUniqueness.main'_of mk m6 h⟩

end PadicSections.GrothendieckTeichmullerTheory
