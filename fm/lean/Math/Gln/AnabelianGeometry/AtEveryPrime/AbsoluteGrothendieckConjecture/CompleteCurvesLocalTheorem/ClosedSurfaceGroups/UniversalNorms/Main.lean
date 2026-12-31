import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PeriodMapRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.CuspSpanKilled
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.CuspSpanSaturated
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.WeightZeroValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.ConstantClass.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem two_le_rank_of_level₂_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hl : z.Level) : 2 ≤ M.h := by
  obtain ⟨-, -, -, ⟨XX, hXX⟩, hs, -⟩ := h.cl X M z
  have h1 := hs XX hXX
  have h2 := ((h.ex.2.2.2 X).2.2 M).1
  obtain ⟨x, hx⟩ : XX.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun e => ?_
    rw [e, Finset.sum_empty] at h1
    omega
  obtain ⟨σ, τ, -, -, hi⟩ := TransportRankOne.Res.exists_linearIndependent_periods₂_atEveryPrime (W71.etaExistsUnique_holds₂ p) h.cl z hl x (hXX.1 x hx) (fun _ => True)
    (AbsoluteGrothendieck.PointsSpecialisationsForms.Dx.ev_true _ fun _ => trivial)
  simpa using hi.fintype_card_le_finrank

variable (p) in
theorem no_universal_unramified_norm_atEveryPrime : CompleteCurveLocalTheorem₂.Q.S0_Of_atEveryPrime p := by
  intro h X M z _ hlev y hy k W hW l hl
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have h3 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨y, rfl⟩ := X.pr_surjective₅ y
  have hk : ∀ k, X.pr y ∈ abModPowKernelAtEveryPrime M k := fun k => (hy k _ (fx4_Vk_isModPowerKernel_atEveryPrime M k)).1
  have hab : M.ab (X.pr y) = 0 := funext fun i => padicInt_eq_zero_of_forall_pow_dvd _ fun m => (pow_dvd_iff_toZModPow_eq_zero₃ m _).2 ((hk m).2 i)
  have hyV : y ∈ M.up.V := (M.hV y).2 (hk 0).1
  obtain rfl : W = abModPowKernelAtEveryPrime M k := Subgroup.ext fun v => (hW v).trans (fx4_Vk_isModPowerKernel_atEveryPrime M k v).symm
  refine hom_eq_zero_of_mem_cuspSpan_atEveryPrime M y hyV ?_ _ rfl hab k l hl
  by_contra hne
  obtain ⟨⟨g, n, α, β, x, hM, hc⟩, hcu⟩ := h.cu X M
  obtain ⟨-, -, -, -, hx, hC, hli, hz⟩ := hcu g n α β x hM hc
  obtain ⟨a, t, H, xc, w, hH, -, hw, ht, -, -, hzC, -, -⟩ := hz z
  obtain ⟨act, c, up, U, -, ⟨hP, hF⟩, hBa, hcz, -⟩ := (((h.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hD : CompleteCurveLocalTheorem₂.Up.TransportRankOne.DataAtEveryPrime p M.up act c up U := ⟨hP, hF, hBa⟩
  have hd : ∀ v ∈ M.up.V, M.up.ab v = 0 → dZ p M.δ (M.D v) = 0 := fun v hv h0 =>
    (CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra.dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M.up act c up U hD v hv).trans (by rw [h0, binomialMonomial_zero, sub_self])
  have hβ : z.β = beta p z.G.io z.G.θ c := by
    funext a
    simp only [ClosedSurfaceClasses.L0.PtAtEveryPrime.β, beta, hcz]
  have hTw : TwV p act c U (H ⊓ act.G) (fun f => M.D (x f)) a :=
    ⟨fun f σ => M.up.ab (t f σ), fun f σ hσ => by
      obtain ⟨-, -, e1, e2⟩ := ht f ⟨σ, hP.1 hσ.2⟩ hσ.1
      exact ⟨(hF.2.2.2.2 ⟨σ, hP.1 hσ.2⟩ hσ.2 _ (x f).2).symm.trans e1, fun j => (hcz j _).trans (e2 j)⟩⟩
  have hdx := fun f => hd _ (x f).2 (M.up.cap.2 _ (hx f))
  have hTW : ∀ ζ, TransportRankOne.IsPrimePowerTorsionPoint p ζ → ∀ f,
      (M.T.map (TransportRankOne.evZ p ζ)).mulVec (TorsionPointFibre.vz p ζ (M.D (x f))) = TorsionPointFibre.vz p ζ (M.D (x f)) := fun ζ hζ f => by
    obtain ⟨hHT, H0, H1, n1, c1, -, hSA⟩ := id hBa
    obtain ⟨t', u', hL⟩ := hSA.2.2.2.2.1
    have := Fl.map_evZ_mul_twisted_values_eq (TransportRankOne.torsionTranslationRingHom_main p) hHT hL (fun i j r hr => hSA.2.2.1 r hr i j)
      (Fl.isThetaEigenOneAtTorsion_of_twisted_atEveryPrime (TransportRankOne.torsionTranslationRingHom_main p) h.b0.tj hp3 hBa _ (hH.inter act.G_open) hTw hL) hζ
    exact funext fun r => congrFun (congrFun this r) f
  have hw' : w = fun f r => onZ z.G.io z.β (M.D (x f) r) := funext fun f => funext (hw f)
  obtain ⟨x0, v, hv, hη, hg⟩ := S0.weightZeroCycleConstantClass_of_eigensections₂_atEveryPrime p (EigensectionsModuloSubmodule.surfaceGroupEigensections_holds₃ p) (EigensectionsModuloSubmodule.minorLogDerivIndependent_holds₃ p) h.b0.tj h.b0.eig hp3 M.d M.e M.FreeModuleRank₂ act c up
    U M.T M.δ _ _ hBa (H ⊓ act.G) n (fun f => M.D (x f)) a
    (hH.inter act.G_open) (fun σ hσ m => CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra.dZ_omv_eq_act_atEveryPrime M.up act c up U hD hσ.2 m) hTw hC hdx (M.D y)
    (LinearIndependent.finCons' (M.D y) _ hli fun f u hu e => by
      by_contra hf
      refine hne (mem_cuspSpan_of_smul_mem_atEveryPrime h.cu M (two_le_rank_of_level₂_atEveryPrime h z hlev) hf ?_)
      rw [hC, eq_neg_of_add_eq_zero_left e]
      exact neg_mem hu)
    (hd y hyV ((M.hab y hyV).trans hab))
    (weight_zero_mod_cusps_of_weight_one_vanish_atEveryPrime hp3 M x hD hdx hTW hC H hH (fun f σ hσ => ⟨_, (ht f σ hσ).2.2.1⟩) y hy) z.G z.β hβ
    (TransportRankOne.S0.sz_beta_inj_atEveryPrime h.cl z) z.T (by
      rw [← hw', ← hzC]
      exact (h.gr X.P M.up M.up z.up LinearMap.id z.β le_rfl (fun _ _ => rfl) rfl).1) fun x0 h0 => by
      obtain ⟨-, -, -, -, -, -, hK, -, hcl⟩ := h.upper_classesOfPoint X.P M.up z.up
      have : Module.Finite z.G.CC (KK z.β z.T M.δ x0) := (hK x0).1
      obtain ⟨h1, -, -, -, L, x1, F, h2, -, h3, -⟩ := hcl x0
        (Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e))
      exact ⟨h1, L, x1, F, h2, fun σ => (h3 σ).1⟩
  refine hlev x0 ?_ hη
  have := ((h.cl X M z).2.2.2.2.2.2.1 x0).1
  refine Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e => ?_))
  have h1 : v ∈ z.CuspSections₂ x0 := by
    rw [show z.CuspSections₂ x0 = z.K x0 from e]
    exact hv
  have h2 : v ∈ z.C := h1.2
  rw [hzC] at h2
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
  refine one_ne_zero (hg 1 f ?_)
  rw [one_smul, ← hf]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (funext (hw i))

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
