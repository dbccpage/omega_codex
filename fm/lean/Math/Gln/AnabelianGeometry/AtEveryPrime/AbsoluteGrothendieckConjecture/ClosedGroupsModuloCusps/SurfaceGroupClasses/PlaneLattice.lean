import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneBase

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ toV form beta FunAuxiliaryStatement IndependenceStatement Eqv onS groupInversionSubst)
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SrcAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane.Src
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def pb (H : Subgroup s.Γ) (b : s.IsPlaneBase H) : PBAtEveryPrime p M.h where
  K := s.G.CC
  p3 := b.p3
  hFun := b.hFun
  hInd := b.hInd
  norm_p := s.G.norm_p
  io := s.G.io
  io_norm := s.G.io_norm
  F := s.G.FF
  F_closed := b.F_closed
  io_mem_field := b.io_mem_field
  β := s.β
  γ := s.γ
  β_lin := b.β_lin
  γ_lin := b.γ_lin
  β_F := b.β_F
  γ_F := b.γ_F
  β_low := b.β_low
  cr := s.S.vr
  radius_mem_field := b.radius_mem_field
  planeConstantNeZero := s.S.baseElementNeZero
  dom := b.dom
  ne_expConvergenceRadius := b.ne_expConvergenceRadius
  Γ := H
  isom := fun σ c => s.S.isom σ c
  planePadicIntFixed := fun σ a => b.padicIntFixed σ a
  F_stab := fun σ => b.F_stab σ
  χ := s.S.chi.comp H.subtype
  act := s.actB.comp H.subtype
  β_act := fun σ a => b.β_act σ a
  γ_act := fun σ a => b.γ_act σ a
  De := s.S.De.subgroupOf H
  Mem_field_of_fixed := b.Mem_field_of_fixed
  Chi_act_trivial_on_De := fun σ hσ => ⟨(b.Chi_act_trivial_on_De σ hσ).1, (b.Chi_act_trivial_on_De σ hσ).2.1⟩
  ax := b.ax
  tf := b.tf
  gen := by
    obtain ⟨y, h1, h2⟩ := b.gen
    exact ⟨y, fun k => ⟨(h1 k).1, (h1 k).2.1, fun σ => (h1 k).2.2 σ⟩, h2⟩

def OnP : Prop :=
  (∃ j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC, (∀ f, j f = s.onP f) ∧ ∀ a, j (MvPowerSeries.C a) = kC (s.G.io a)) ∧
  (∀ a, s.iwasawaToPlane (th p a) = ex (s.β a) (s.γ a)) ∧ (∀ f, restrictYZero (s.onP f) = onS s.G.io s.β f) ∧
  (∀ f, s.onP (groupInversionSubst p f) = io2 (s.onP f)) ∧
  (∀ t u, isLogHodgeTateDecomposition p M.d M.e s.c s.up t u → ∀ f, s.onP (senDerivation₂ p M.d M.e s.c t f) = PlaneEulerOperator (s.onP f)) ∧
  (∀ (σ : s.Γ) f, s.onP (semilinearSeriesAction₂ p s.act (s.O.res σ) f) = s.a2 σ (s.onP f)) ∧
  (∀ (σ : s.Γ) f, s.iwasawaToPlane (openActionSubst p s.act (s.O.res σ) f) = s.a2 σ (s.iwasawaToPlane f)) ∧
  (∀ (k : ℕ) f, (∀ I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I f = 0) → Deg k (s.onP f)) ∧
  ∀ f, co (s.onP f) 0 0 = s.G.io (MvPowerSeries.constantCoeff f)

def CorrectedPlaneSenMatrix : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC) := s.T + Matrix.diagonal fun _ => s.onP (OpenSubgroupModule.lg p M.lam)

end SrcAtEveryPrime

variable (p) in
open Classical in
def PlaneSplittingModCuspVectorAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (b : s.IsPlaneBase H), s.OnP →
    ∀ (g : ℕ) (α β : Fin g → M.V) (y : Fin 1 → M.V) (cu : Fin M.R → IteratedPowerSeries s.G.CC), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β y →
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y → cu = (fun r : Fin M.R => s.iwasawaToPlane (M.D (y 0) r)) → ThP s.T cu = cu →
    (s.γ = 0 ∨ ∑ r : Fin M.R, s.β (s.δ r) * co (cu r) 0 1 ≠ 0) →
    ∀ x : s.G.CC, ∃ (CE : ℝ) (n0 : ℕ) (XX : Finset s.G.CC), (∀ y ∈ XX, ∀ y' ∈ XX, Eqv s.β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv s.β x y → y = x) ∧ ∀ n : ℕ, n0 ≤ n →
    ∃ (N : ℕ) (w : Fin N → Fin M.R → IteratedPowerSeries s.G.CC) (xs : Fin N → s.G.CC),
      (∀ j : Fin N, xs j ∈ XX ∧ (∀ r : Fin M.R, (s.pb H b).A n ⊤ (w j r)) ∧ dP s.β s.γ s.δ (w j) = 0 ∧
        wg cu (ThP s.CorrectedPlaneSenMatrix (w j) - (1 + kC (xs j) * PowerSeries.X : IteratedPowerSeries s.G.CC) • w j) = 0) ∧
      ∀ (r0 l0 : Fin M.R) (η : Fin M.R → IteratedPowerSeries s.G.CC), η = (fun r : Fin M.R => s.iwasawaToPlane (kos p s.δ r0 l0 r)) →
        ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j : Fin N, (s.pb H b).A n ⊤ (f j)) ∧
        wg cu ((PowerSeries.X : IteratedPowerSeries s.G.CC) • η - ∑ j : Fin N, f j • w j) = 0 ∧
        ∀ q : Fin (M.R * M.R), (s.pb H b).sp n
          (wg cu (∑ j ∈ Finset.univ.filter (fun j : Fin N => xs j = x), f j • w j) q) ≤ CE * (p : ℝ) ^ n

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane
