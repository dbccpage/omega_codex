import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Classes.PeriodMapRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UniversalNorms.CuspSpanSaturation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UniversalNorms.CuspSpanAnnihilation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UniversalNorms.WeightZeroValues

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.UniversalNormsCuspSpan
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem two_le_rank_of_level (h : ClassHypotheses p) {X : Ctx p} {M : Mod X} (z : Pt M) (hl : z.Level) : 2 ≤ M.h := by
  obtain ⟨-, -, -, ⟨XX, hXX⟩, hs, -⟩ := h.cl X M z
  have h1 := hs XX hXX
  have h2 := ((h.ex.2.2.2 X).2.2 M).1
  obtain ⟨x, hx⟩ : XX.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun e => ?_
    rw [e, Finset.sum_empty] at h1
    omega
  obtain ⟨σ, τ, -, -, hi⟩ := TransportRankOne.Res.exists_linearIndependent_periods (W71.etaExistsUnique_holds₂ p) h.cl z hl x (hXX.1 x hx) (fun _ => True)
    (AbsoluteGrothendieck.PointsSpecialisationsForms.Dx.ev_true _ fun _ => trivial)
  simpa using hi.fintype_card_le_finrank

variable (p) in
theorem noUniversalUnramifiedNorm_of_hypotheses : CompleteCurveLocalTheorem.S0_Of p := by
  intro h hB X M z _ hlev y hy k W hW l hl
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have h3 : p ≠ 2 := X.hyp.1.1
    omega
  obtain ⟨y, rfl⟩ := X.pr_surjective₅ y
  have hk : ∀ k, X.pr y ∈ modPowerKernel M k := fun k => (hy k _ (fx4_Vk_isModPowerKernel M k)).1
  have hab : M.ab (X.pr y) = 0 := funext fun i => padicInt_eq_zero_of_forall_pow_dvd _ fun m => (pow_dvd_iff_toZModPow_eq_zero₃ m _).2 ((hk m).2 i)
  have hyV : y ∈ M.up.V := (M.hV y).2 (hk 0).1
  obtain rfl : W = modPowerKernel M k := Subgroup.ext fun v => (hW v).trans (fx4_Vk_isModPowerKernel M k v).symm
  refine isHom_modPowerKernel_apply_eq_zero_of_D_mem_C M y hyV ?_ _ rfl hab k l hl
  by_contra hne
  obtain ⟨⟨g, n, α, β, x, hM, hc⟩, hcu⟩ := h.cu X M
  obtain ⟨-, -, -, -, hx, hC, hli, hz⟩ := hcu g n α β x hM hc
  obtain ⟨a, t, H, xc, w, hH, -, hw, ht, -, -, hzC, -, -⟩ := hz z
  obtain ⟨act, c, up, U, -, ⟨hP, hF⟩, hBa, hcz, -⟩ := (((h.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hD : ClosedSurfaceGroupGalois.Up.TransportRankOne.Data p M.up act c up U := ⟨hP, hF, hBa⟩
  have hd : ∀ v ∈ M.up.V, M.up.ab v = 0 → dZ p M.δ (M.D v) = 0 := fun v hv h0 =>
    (ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra.boundary_foxDerivative_eq M.up act c up U hD v hv).trans (by rw [h0, binomialMonomial_zero, sub_self])
  have hβ : z.β = beta p z.G.io z.G.θ c := by
    funext a
    simp only [ClosedSurfaceGroupGalois.L0.Pt.β, beta, hcz]
  obtain ⟨x0, v, hv, hη, hg⟩ := hB hp3 M.d M.e M.FreeModuleRank act c up U M.T hBa (H ⊓ act.G) M.δ n (fun f => M.D (x f)) a
    (hH.inter act.G_open) (fun σ hσ m => ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra.boundary_moduleAction_comm M.up act c up U hD hσ.2 m)
    ⟨fun f σ => M.up.ab (t f σ), fun f σ hσ => by
      obtain ⟨-, -, e1, e2⟩ := ht f ⟨σ, hP.1 hσ.2⟩ hσ.1
      exact ⟨(hF.2.2.2.2 ⟨σ, hP.1 hσ.2⟩ hσ.2 _ (x f).2).symm.trans e1, fun j => (hcz j _).trans (e2 j)⟩⟩
    (fun f => hd _ (x f).2 (M.up.cap.2 _ (hx f))) (M.D y)
    (LinearIndependent.finCons' (M.D y) _ hli fun f u hu e => by
      by_contra hf
      refine hne (mem_C_of_smul_mem h.cu M (two_le_rank_of_level h z hlev) hf ?_)
      rw [hC, eq_neg_of_add_eq_zero_left e]
      exact neg_mem hu)
    (hd y hyV ((M.hab y hyV).trans hab))
    (wt0c_D_of_weightOne_vanish hp3 M x hC H hH (fun f σ hσ => ⟨_, (ht f σ hσ).2.2.1⟩) y hy) z.G z.β hβ
    (TransportRankOne.S0.sz_beta_inj h.cl z) fun x0 h0 => by
      obtain ⟨-, -, -, -, -, -, hK, -, hcl⟩ := h.upper_classesOfPoint X.P M.up z.up
      have : Module.Finite z.G.CC (KK z.β (M.T.map (onS z.G.io z.β)) M.δ x0) := (hK x0).1
      obtain ⟨h1, -, -, -, L, x1, F, h2, -, h3, -⟩ := hcl x0
        (Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e))
      exact ⟨h1, L, x1, F, h2, fun σ => (h3 σ).1⟩
  refine hlev x0 ?_ hη
  have := ((h.cl X M z).2.2.2.2.2.2.1 x0).1
  refine Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e => ?_))
  have h1 : v ∈ z.CuspSectionSpace x0 := by
    rw [show z.CuspSectionSpace x0 = z.K x0 from e]
    exact hv
  have h2 : v ∈ z.C := h1.2
  rw [hzC] at h2
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
  refine one_ne_zero (hg 1 f ?_)
  rw [one_smul, ← hf]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (funext (hw i))

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.UniversalNormsCuspSpan
