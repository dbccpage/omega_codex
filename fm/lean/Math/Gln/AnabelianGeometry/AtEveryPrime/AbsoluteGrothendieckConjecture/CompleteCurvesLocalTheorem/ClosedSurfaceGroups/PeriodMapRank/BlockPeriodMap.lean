import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.BlockPeriodMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.LatticeMapPullback

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Res (hy_eq_zero_of_Ev_eq_zero Ev_mono₂ minor_eq_zero_of_not_linearIndependent continuous_addHom_toV_eq_form)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_P_hom_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.RepresentsMarkedClass₂ x)
    {L : Subfield z.G.CC} (hle : z.G.FF ≤ L) (hE : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x)) (i : Fin M.h) :
    GaussFieldAbelConverse.Hom L fun σ => z.P x (sz_j z.G hle σ) i := by
  have hs : ∀ σ : isometricAutFixing L, σ.1 x = x + z.β (z.P x (sz_j z.G hle σ)) := fun σ =>
    sz_P_spec_atEveryPrime z x (sz_j z.G hle σ) (hE σ)
  have hadd : ∀ σ τ : isometricAutFixing L, z.P x (sz_j z.G hle (σ * τ)) =
      z.P x (sz_j z.G hle σ) + z.P x (sz_j z.G hle τ) := by
    intro σ τ
    apply sz_beta_inj_atEveryPrime hC z
    have h1 : (σ * τ).1 x = σ.1 (τ.1 x) := rfl
    rw [hs (σ * τ), hs τ, map_add, hs σ, σ.2.2 _ (hle (r1_beta_mem_atEveryPrime z _)), add_assoc] at h1
    rw [sz_beta_add_atEveryPrime]
    exact add_left_cancel h1
  refine ⟨fun σ τ => congrFun (hadd σ τ) i, fun k => ?_⟩
  obtain ⟨-, -, -, hk⟩ := ((hC X M z).2.2.2.2.2.2.2.2 x hx).1
  obtain ⟨T, hT, hT2⟩ := hk k
  refine ⟨T, fun s hs' => ?_, fun σ τ hστ => ?_⟩
  · obtain ⟨q, h0, h1, h2⟩ := hT s hs'
    exact ⟨q, h0, fun n => hle (h1 n), h2⟩
  · have h1 := hT2 (sz_j z.G hle (σ⁻¹ * τ)) (fun s hs' => by
      show (σ⁻¹).1 (τ.1 s) = s
      rw [← hστ s hs']
      exact σ.1.symm_apply_apply s) i
    have h2 := congrFun (hadd σ (σ⁻¹ * τ)) i
    rw [mul_inv_cancel_left] at h2
    show PadicInt.toZModPow k (z.P x (sz_j z.G hle σ) i) = PadicInt.toZModPow k (z.P x (sz_j z.G hle τ) i)
    rw [h2, Pi.add_apply, map_add]
    obtain ⟨b, hb⟩ := h1
    rw [hb, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

theorem r1_rank_atEveryPrime (hH : EtaExistsUnique p) (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (x : z.G.CC) (hx : z.RepresentsMarkedClass₂ x) (hl : z.eta x ≠ 0) (Q : z.G.De → Prop) (hQ : z.G.HoldsOnOpenGaussSubgroup Q) :
    ∃ σ τ, Q σ ∧ Q τ ∧ LinearIndependent ℤ_[p] ![z.P x σ, z.P x τ] := by
  classical
  by_contra hcon
  obtain ⟨hG, hEu, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  apply hl
  by_cases h0 : ∀ σ, Q σ → z.P x σ = 0
  · exact hy_eq_zero_of_Ev_eq_zero hH z.G _ hG (Ev_mono₂ z.G hQ fun σ hσ => (h0 σ hσ).symm)
  push Not at h0
  obtain ⟨σ0, hσ0, ha⟩ := h0
  set a := z.P x σ0 with hadef
  have key : ∀ (i j : Fin M.h) (k : Fin (M.d + 1)), z.G.zp (a i) * z.eta x j k = z.G.zp (a j) * z.eta x i k := by
    intro i j k
    let π : (Fin M.h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) :=
      LinearMap.pi fun _ => a i • LinearMap.proj j - a j • LinearMap.proj i
    have hπ : ∀ (b : Fin M.h → ℤ_[p]) (t : Fin 1), π b t = a i * b j - a j * b i := fun b t => by simp [π]
    obtain ⟨h1, h2⟩ := ((hH _ _ z.G).2.1 _ hG).2.2.2.1 1 π
    have h3 := hy_eq_zero_of_Ev_eq_zero hH z.G _ h1 (Ev_mono₂ z.G hQ fun τ hτ => by
      funext t
      rw [hπ, minor_eq_zero_of_not_linearIndependent (fun hi => hcon ⟨σ0, τ, hσ0, hτ, hi⟩)]
      rfl)
    have h4 := h2 0 k
    rw [h3] at h4
    simp only [hπ, Pi.single_apply, mul_ite, mul_one, mul_zero, map_sub, apply_ite z.G.zp, map_zero, sub_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Pi.zero_apply] at h4
    exact sub_eq_zero.1 h4.symm
  have hβ : z.β a ≠ 0 := fun h => ha (sz_beta_inj_atEveryPrime hC z (h.trans (by simp [PtAtEveryPrime.β, form])))
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 ha
  funext i k
  have h5 : z.β a * z.eta x i k = z.G.zp (a i) * ∑ j, z.G.θ j * z.E x j k := by
    simp only [PtAtEveryPrime.β, PtAtEveryPrime.E, GF.frm, form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have := key i l k
    simp only [GF.zp, RingHom.comp_apply] at this ⊢
    linear_combination (-(z.G.θ j * z.G.io (z.c j l))) * this
  rw [hEu k, mul_zero] at h5
  exact (mul_eq_zero.1 h5).resolve_left hβ

theorem r1_up_wt_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab)
    (F : padicRationalSpace p M.h →+ ℂ_[p]) (hF : Continuous F) (hs : ∀ σ ∈ act.G, ∀ a, F (act σ a) = σ • F a) :
    M.MarkedFormHasWeight₂ 0 fun i => F (Pi.single i 1) := by
  have e : (fun v : M.V => form (fun i => F (Pi.single i 1)) (M.ab v)) = fun v : M.V => F (toV p (M.ab v)) :=
    funext fun v => (continuous_addHom_toV_eq_form F hF _).symm
  unfold ModAtEveryPrime.MarkedFormHasWeight₂
  rw [e]
  refine ⟨act.G, act.G_open, hP.1, ⟨hF.comp (continuous_pi fun i => ?_), fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · exact continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.1 (hP.2.2.1 i).1)
  · rw [← map_add]
    refine congrArg F (funext fun i => ?_)
    have := (hP.2.2.1 i).2 u u.2 v v.2
    simp only [toV, Subgroup.coe_mul, Pi.add_apply, this, PadicInt.coe_add]
  · have e2 : toV p (M.ab (X.ρ σ u)) = act σ (toV p (M.ab u)) := funext fun i => hP.2.2.2.2 σ hσ u u.2 i
    simp only [zpow_zero, Units.val_one, map_one, one_mul]
    rw [e2, hs σ hσ]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
