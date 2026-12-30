import Gln.AbcConjecture.NumberFields.Torelli.Curve.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open Topology Filter MeasureTheory Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ} {q : E × ℂ}

def IsHolomorphicInFst (F : E × ℂ → ℂ) (q : E × ℂ) : Prop :=
  ∃ F' : E × ℂ → E →L[ℂ] ℂ, ∀ᶠ r in 𝓝 q,
    ContinuousAt F r ∧ ContinuousAt F' r ∧ HasFDerivAt (fun z => F (z, r.2)) (F' r) r.1

theorem isHolomorphicInFst_of_sum {ι : Type} [Fintype ι] {k : ι → ℂ → ℂ} {g : ι → E × ℂ → ℂ}
    (hk : ∀ i, ∀ᶠ y in 𝓝 q.2, ContinuousAt (k i) y) (hg : ∀ i, AnalyticAt ℂ (g i) q)
    (h : F =ᶠ[𝓝 q] fun r => ∑ i, k i r.2 * g i r) : IsHolomorphicInFst F q := by
  refine ⟨fun r => ∑ i, k i r.2 • (fderiv ℂ (g i) r ∘L .inl ℂ E ℂ), ?_⟩
  filter_upwards [h.eventuallyEq_nhds, continuousAt_snd.eventually (eventually_all.2 hk),
    eventually_all.2 fun i => (hg i).eventually_analyticAt] with r h hk hg
  refine ⟨ContinuousAt.congr ?_ h.symm, ?_, ?_⟩
  · exact tendsto_finsetSum _ fun i _ => (hk i).snd''.mul (hg i).continuousAt
  · exact tendsto_finsetSum _ fun i _ => (hk i).snd''.smul ((hg i).fderiv.continuousAt.clm_comp continuousAt_const)
  · exact (HasFDerivAt.fun_sum fun i _ => ((hg i).differentiableAt.hasFDerivAt.comp r.1
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) r.1 r.2)).const_mul (k i r.2)).congr_of_eventuallyEq
      (((Continuous.prodMk_left r.2).tendsto r.1).eventually h)

theorem analyticAt_integral [FiniteDimensional ℂ E] {K : Set ℂ} (hK : IsCompact K) {z₀ : E}
    (h₀ : ∀ z, ∀ c ∉ K, F (z, c) = 0) (h : ∀ c ∈ K, IsHolomorphicInFst F (z₀, c)) :
    AnalyticAt ℂ (fun z => ∫ c, F (z, c)) z₀ ∧
      ∀ ζ, fderiv ℂ (fun z => ∫ c, F (z, c)) z₀ ζ = ∫ c, fderiv ℂ (fun z => F (z, c)) z₀ ζ := by
  let F' (r : E × ℂ) := fderiv ℂ (fun z => F (z, r.2)) r.1
  have : ∀ᶠ z in 𝓝 z₀, ∀ c ∈ K,
      ContinuousAt F (z, c) ∧ ContinuousAt F' (z, c) ∧ HasFDerivAt (fun z => F (z, c)) (F' (z, c)) z := by
    refine hK.eventually_forall_of_forall_eventually fun c hc => ?_
    obtain ⟨D, h⟩ := h c hc
    filter_upwards [h, h.eventually_nhds] with r h h'
    exact ⟨h.1, h.2.1.congr (h'.mono fun _ h => h.2.2.fderiv.symm), h.2.2.differentiableAt.hasFDerivAt⟩
  obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.eventually_iff.1 this
  have := FiniteDimensional.proper ℂ E
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ ε).prod hK).exists_bound_of_continuousOn (f := F')
    fun r hr => (h hr.1 _ hr.2).2.1.continuousWithinAt
  have i (z) (hz : z ∈ closedBall z₀ ε) : IntegrableOn (fun c => F (z, c)) K :=
    ContinuousOn.integrableOn_compact hK fun c hc =>
      ((h hz c hc).1.comp (Continuous.prodMk_right z).continuousAt).continuousWithinAt
  have i' (z) (hz : z ∈ closedBall z₀ ε) : IntegrableOn (fun c => F' (z, c)) K :=
    ContinuousOn.integrableOn_compact hK fun c hc =>
      ((h hz c hc).2.1.comp (Continuous.prodMk_right z).continuousAt).continuousWithinAt
  have d (z) (hz : z ∈ ball z₀ ε) : HasFDerivAt (fun z => ∫ c, F (z, c)) (∫ c in K, F' (z, c)) z := by
    rw [← funext fun z => setIntegral_eq_integral_of_forall_compl_eq_zero (h₀ z)]
    have n := closedBall_mem_nhds_of_mem hz
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z c => F' (z, c)) (bound := fun _ => C) n
      (mem_of_superset n fun z hz => (i z hz).1) (i z (mem_of_mem_nhds n)) (i' z (mem_of_mem_nhds n)).1
      (ae_restrict_of_forall_mem hK.measurableSet fun c hc z hz => hC _ ⟨hz, hc⟩)
      (continuousOn_const.integrableOn_compact hK)
      (ae_restrict_of_forall_mem hK.measurableSet fun c hc z hz => (h hz c hc).2.2)
  have := AbcNumberFields.Torelli.curveStages.all
  refine ⟨AbcNumberFields.Torelli.osgood isOpen_ball (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) _
    (mem_ball_self hε), fun ζ => ?_⟩
  rw [(d _ (mem_ball_self hε)).fderiv, ContinuousLinearMap.integral_apply (i' _ (mem_closedBall_self hε.le))]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc => by simp [F', h₀ _ c hc]

end MainClauses.AnabelianReciprocity.Forms.Prym.Families
