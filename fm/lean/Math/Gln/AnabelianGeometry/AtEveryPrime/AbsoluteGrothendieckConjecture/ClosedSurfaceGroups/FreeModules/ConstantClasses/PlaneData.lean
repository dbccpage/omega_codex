import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PlaneData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.BaseOverPoint

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SrcAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def pb (H : Subgroup s.Γ) (b : s.BaseProperties H) : PBAtEveryPrime p M.h where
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
  planePadicIntFixed := fun σ a => b.smulPadicInt σ a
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

end SrcAtEveryPrime

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
