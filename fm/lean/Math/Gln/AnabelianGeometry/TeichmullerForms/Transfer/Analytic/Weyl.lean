import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Mollifier

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory Complex ComplexConjugate
open scoped ContDiff Convolution Real

variable {d : ℕ} {M : RiemannDomain d} {f : M → ℂ} {ρ : (Fin d → ℂ) → ℝ} {x : Fin d → ℂ} {r : ℝ}

theorem integral_smul_of_invariant (hρ : IsKernel r ρ) (hi : ∀ (c : ℂ) y, ‖c‖ = 1 → ρ (c • y) = ρ y)
    {H : (Fin d → ℂ) → ℂ} (hc : Continuous H) (hH : DifferentiableOn ℂ H (closedBall x r)) :
    ∫ y, ρ y • H (x - y) = (∫ y, ρ y) • H x := by
  have hρc := hρ.1.continuous
  have h1 (θ : ℝ) : ∫ y, ρ y • H (x - circleMap 0 1 θ • y) = ∫ y, ρ y • H (x - y) := by
    have h : MeasurePreserving fun y : Fin d → ℂ => circleMap 0 1 θ • y := by
      convert volume_preserving_pi fun _ : Fin d => (rotation (Circle.exp θ)).measurePreserving
      simp [circleMap]
    conv_rhs => rw [← h.map_eq, integral_map h.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [hi (circleMap 0 1 θ) _ (by simp)]
  have h2 y : ∫ θ in Icc 0 (2 * π), ρ y • H (x - circleMap 0 1 θ • y) = (2 * π) • ρ y • H x := by
    by_cases hy : ρ y = 0
    · simp [hy]
    have hd : DifferentiableOn ℂ (fun ζ : ℂ => H (x - ζ • y)) (closedBall 0 |1|) :=
      hH.comp (by fun_prop) fun ζ hζ => by
        simpa [norm_smul] using (mul_le_of_le_one_left (norm_nonneg y) (by simpa using hζ : ‖ζ‖ ≤ 1)).trans
          (mem_closedBall_zero_iff.1 (hρ.2 (subset_tsupport _ hy)))
    have := (hd.diffContOnCl_ball subset_rfl).circleAverage
    rw [Real.circleAverage, inv_smul_eq_iff₀ Real.two_pi_pos.ne', intervalIntegral.integral_of_le Real.two_pi_pos.le,
      zero_smul, sub_zero] at this
    rw [integral_smul, integral_Icc_eq_integral_Ioc, this, smul_comm]
  have h3 : Integrable (Function.uncurry fun θ y => ρ y • H (x - circleMap 0 1 θ • y))
      ((volume.restrict (Icc 0 (2 * π))).prod volume) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := univ ×ˢ tsupport ρ) ?_ fun q hq => by
      simp [Function.uncurry, image_eq_zero_of_notMem_tsupport (f := ρ) (x := q.2) (by simpa using hq)]
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_Icc.prod hρ.hasCompactSupport)
  have := integral_integral_swap h3
  simp only [h1, h2] at this
  rw [integral_smul, integral_smul_const, setIntegral_const, Real.volume_real_Icc_of_le Real.two_pi_pos.le,
    sub_zero] at this
  exact smul_right_injective _ Real.two_pi_pos.ne' this

variable (d) in
theorem exists_invariant_kernel (hr : 0 < r) :
    ∃ ρ : (Fin d → ℂ) → ℝ, IsKernel r ρ ∧ (∀ (c : ℂ) y, ‖c‖ = 1 → ρ (c • y) = ρ y) ∧ 0 < ∫ y, ρ y := by
  have h : IsKernel r fun y : Fin d → ℂ => ∏ i, expNegInvGlue (r ^ 2 - ‖y i‖ ^ 2) := by
    refine ⟨contDiff_prod fun i _ => expNegInvGlue.contDiff.comp
      (contDiff_const.sub ((contDiff_apply ℝ ℂ i).norm_sq ℝ)), closure_minimal (fun y hy => ?_) isClosed_closedBall⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => not_lt.1 fun h => ?_)
    exact hy (Finset.prod_eq_zero (Finset.mem_univ i) (expNegInvGlue.zero_of_nonpos (by nlinarith)))
  exact ⟨_, h, fun c y hc => by simp [hc], h.1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    h.hasCompactSupport (fun y => Finset.prod_nonneg fun i _ => expNegInvGlue.nonneg _) (by simp [hr.ne'])⟩

structure IsWeaklyHolomorphic (f : M → ℂ) : Prop where
  isLocallyL2 : IsLocallyL2 f
  eq_zero : ∀ θ j, IsTest θ → ∫ p, wirtinger I j θ p * f p = 0

namespace IsWeaklyHolomorphic
variable (h : IsWeaklyHolomorphic f) {P : Patch M}
include h

theorem differentiableAt (hρ : IsKernel P.r ρ) (hx : x ∈ ball P.centre P.r) :
    DifferentiableAt ℂ (P.mollify ρ f) x := by
  have hp := P.isSection.proj_eq x (P.subset_base le_rfl hx)
  rw [differentiableAt_iff_restrictScalars ℝ ((P.contDiff_mollify hρ h.1).differentiable (by simp) x)]
  have h1 j := P.wirtinger_mollify hρ h.1 (p := P.s x) (hp.symm ▸ hx) I j
  simp only [hp, h.2 _ _ (P.isTest_kernel hρ hx).1] at h1
  simp only [wirtinger, P.diff_mollify hρ h.1, hp] at h1
  generalize fderiv ℝ (P.mollify ρ f) x = L at *
  refine ⟨∑ j, L (Pi.single j 1) • ContinuousLinearMap.proj j, ContinuousLinearMap.ext fun ξ => ?_⟩
  rw [apply_eq_sum_single L]
  refine Eq.trans (b := ∑ j, L (Pi.single j 1) * ξ j) (by simp) (Finset.sum_congr rfl fun j _ => ?_)
  linear_combination 2 * I * (ξ j).im * h1 j - L (Pi.single j 1) * re_add_im (ξ j) -
    (ξ j).im * L (I • Pi.single j 1) * I_sq

theorem contDiffOn (hρ : IsKernel P.r ρ) : ContDiffOn ℂ ∞ (P.mollify ρ f) (ball P.centre P.r) := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing ρ with
  | zero => exact contDiffOn_zero.2 (P.contDiff_mollify hρ h.1).continuous.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply (fun x hx => (h.differentiableAt hρ hx).differentiableWithinAt)
      (by simp) fun ξ => (ih (hρ.fderiv_apply ξ)).congr fun x hx => ?_
    rw [fderivWithin_of_isOpen isOpen_ball hx, ← P.fderiv_mollify hρ h.1,
      (h.differentiableAt hρ hx).fderiv_restrictScalars ℝ]
    rfl

theorem exists_local (p : M) : ∃ (V : Set M) (g : M → ℂ), IsOpen V ∧ p ∈ V ∧ (∀ q ∈ V, SmoothAt ℂ g q) ∧
    f =ᵐ[volume.restrict V] g := by
  obtain ⟨P, rfl⟩ := exists_patch p
  have hr := (half_lt_self P.pos).le
  obtain ⟨ρ, hρ, hi, h0⟩ := exists_invariant_kernel d (half_pos P.pos)
  have hρ' : IsKernel P.r ρ := ⟨hρ.1, hρ.2.trans (closedBall_subset_closedBall hr)⟩
  have hs := P.isSection.mono isOpen_ball (P.subset_base hr)
  refine ⟨_, fun q => (∫ y, ρ y)⁻¹ • P.mollify ρ f (M.proj q), hs.isOpen_image,
    ⟨_, mem_ball_self (half_pos P.pos), rfl⟩, ?_, hs.ae_image.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine smoothAt_proj.comp (((h.contDiffOn hρ').contDiffAt (isOpen_ball.mem_nhds ?_)).const_smul _)
    rw [hs.proj_eq x hx]
    exact ball_subset_ball hr hx
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae
    (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) P.tendsto_bump
      (.of_forall fun n => (mul_div_cancel₀ _ two_ne_zero).ge) ((P.memLp_read h.1).locallyIntegrable one_le_two))]
    with x hx hlim
  obtain ⟨k1, k2⟩ := P.isTest_kernel hρ' (ball_subset_ball hr hx)
  have h1 := P.memLp (isLocallyL2_of_continuous continuous_one)
  have h2 := P.tendsto_integral k1 k2 h.1 ⟨fun _ => h1, h1, by simp⟩
  simp only [Pi.one_apply, map_one, mul_one, ← P.mollify_eq] at h2
  rw [show P.read f x = f (P.s x) from indicator_of_mem (P.subset_base hr hx) _] at hlim
  rw [hs.proj_eq x hx, eq_inv_smul_iff₀ h0.ne']
  refine tendsto_nhds_unique ((hlim.const_smul _).congr fun n => ?_) h2
  have hb : closedBall x (P.r / 2) ⊆ ball P.centre P.r := closedBall_subset_ball' (by linarith [mem_ball.1 hx])
  refine (integral_smul_of_invariant hρ hi (P.contDiff_mollify (P.isKernel_bump n) h.1).continuous
    fun y hy => (h.differentiableAt (P.isKernel_bump n) (hb hy)).differentiableWithinAt).symm.trans
      (integral_congr_ae (ae_of_all _ fun y => ?_))
  by_cases hy : ρ y = 0
  · simp [hy]
  have : x - y ∈ P.base := P.subset_base le_rfl (hb (by simpa using hρ.2 (subset_tsupport _ hy)))
  simp only [Patch.read, indicator_of_mem this, Patch.approx, P.isSection.proj_eq _ this,
    ContinuousLinearMap.lsmul_apply]

theorem exists_holomorphic : ∃ g : M → ℂ, (∀ p, SmoothAt ℂ g p) ∧ f =ᵐ[volume] g := by
  choose V g hV hp hg he using h.exists_local
  have key p q (hq : q ∈ V p) : g q q = g p q :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      ((EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_left (he q))).trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (he p))) ((hV q).inter (hV p))
      (fun y hy => (hg q y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hg p y hy.2).continuousAt.continuousWithinAt) ⟨hp q, hq⟩
  refine ⟨fun p => g p p, fun p => (hg p p (hp p)).congr (eventually_of_mem ((hV p).mem_nhds (hp p)) (key p)), ?_⟩
  obtain ⟨S, hS, hc⟩ := TopologicalSpace.countable_cover_nhds fun p => (hV p).mem_nhds (hp p)
  rw [← Measure.restrict_univ (μ := volume), ← hc]
  refine (ae_restrict_biUnion_iff _ hS _).2 fun p _ => ?_
  filter_upwards [he p, ae_restrict_mem (hV p).measurableSet] with q h1 h2
  rw [h1, key p q h2]

end IsWeaklyHolomorphic

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
