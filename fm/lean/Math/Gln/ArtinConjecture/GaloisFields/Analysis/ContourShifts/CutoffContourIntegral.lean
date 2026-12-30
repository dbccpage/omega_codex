import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter FourierTransform
noncomputable section
namespace ArtinGaloisProofs.A6Cut
open ArtinGalois.AW

def e₁ (ν : ℝ) : ℂ := (deriv η₀ ν : ℝ)

theorem eta_smooth {n : ℕ∞} : ContDiff ℝ n η₀ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem eta_one {x : ℝ} (h : x ≤ 0) : η₀ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem eta_zero {x : ℝ} (h : 1 ≤ x) : η₀ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem eta_mem (x : ℝ) : ‖(η₀ x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h0 := Real.smoothTransition.nonneg (1 - x)
  have h1 := Real.smoothTransition.le_one (1 - x)
  constructor <;> simp only [η₀] <;> linarith

theorem e₁_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e₁ :=
  Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 eta_smooth).2

theorem e₁_supp : HasCompactSupport e₁ := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
  simp only [e₁, Complex.ofReal_eq_zero]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (1 : ℝ)), deriv_const]
    filter_upwards [Iio_mem_nhds hx] with y hy using eta_one (le_of_lt hy)
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)), deriv_const]
    filter_upwards [Ioi_mem_nhds hx] with y hy using eta_zero (le_of_lt hy)

theorem exp_hasDeriv (α : ℂ) (x : ℝ) :
    HasDerivAt (fun ν : ℝ => exp (α * ν)) (α * exp (α * x)) x := by
  have h := ((hasDerivAt_id (x : ℂ)).const_mul α).cexp.comp_ofReal
  simpa [mul_comm] using h

theorem integrable_cpt {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (α : ℂ) :
    Integrable fun ν : ℝ => f ν * exp (α * ν) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right

theorem hat_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) (α : ℂ) :
    hat (deriv f) α = -α * hat f α := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.1 hf
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := deriv f) (v := fun ν : ℝ => exp (α * ν)) (v' := fun ν : ℝ => α * exp (α * ν))
    (fun x _ => (hd x).hasDerivAt) (fun x _ => exp_hasDeriv α x)
    (((integrable_cpt hf.continuous hc α).const_mul α).congr (ae_of_all _ fun x => mul_left_comm _ _ _))
    (integrable_cpt hd'.continuous hc.deriv α) (integrable_cpt hf.continuous hc α)
  have h' : α * hat f α = -hat (deriv f) α := by
    simp only [hat]
    rw [← integral_const_mul, ← h]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
  linear_combination h'

theorem decay {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (b : ℝ) : ∀ r : ℕ, ∃ K, 0 ≤ K ∧ ∀ α : ℂ, |α.re| ≤ b → ‖α‖ ^ r * ‖hat f α‖ ≤ K := by
  intro r
  induction r generalizing f with
  | zero =>
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    refine ⟨Real.exp (b * R) * ∫ x, ‖f x‖, mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun x => norm_nonneg _), fun α hα => ?_⟩
    rw [pow_zero, one_mul, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (integrable_cpt hf.continuous hc α).norm
      ((hf.continuous.integrable_of_hasCompactSupport hc).norm.const_mul _) fun x => ?_)
    by_cases hx : f x = 0
    · simp [hx]
    · have hxR : |x| ≤ R := by simpa using hR (subset_tsupport f hx)
      simp only [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      calc α.re * x ≤ |α.re * x| := le_abs_self _
        _ = |α.re| * |x| := abs_mul _ _
        _ ≤ b * R := mul_le_mul hα hxR (abs_nonneg _) ((abs_nonneg _).trans hα)
  | succ n ih =>
    obtain ⟨K, hK0, hK⟩ := ih (contDiff_infty_iff_deriv.1 hf).2 hc.deriv
    refine ⟨K, hK0, fun α hα => ?_⟩
    have h := hK α hα
    rw [hat_deriv hf hc, norm_mul, norm_neg, ← mul_assoc, ← pow_succ] at h
    exact h

theorem decay' {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (r : ℕ) (b : ℝ) : ∃ K, ∀ α : ℂ, |α.re| ≤ b → ‖hat f α‖ ≤ K * (1 + ‖α‖) ^ (-(r : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := decay hf hc b r
  obtain ⟨L, hL0, hL⟩ := decay hf hc b 0
  refine ⟨2 ^ (r - 1) * (L + K), fun α hα => ?_⟩
  have h1 : 0 < 1 + ‖α‖ := by positivity
  rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1 r)]
  have h2 := mul_le_mul_of_nonneg_left (add_pow_le zero_le_one (norm_nonneg α) r) (norm_nonneg (hat f α))
  refine h2.trans ?_
  have hl : ‖hat f α‖ ≤ L := by simpa using hL α hα
  calc ‖hat f α‖ * (2 ^ (r - 1) * (1 ^ r + ‖α‖ ^ r))
      = 2 ^ (r - 1) * (‖hat f α‖ + ‖α‖ ^ r * ‖hat f α‖) := by ring
    _ ≤ 2 ^ (r - 1) * (L + K) := by gcongr; exact hK α hα

theorem hat_diff {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Differentiable ℂ (hat f) := by
  intro z
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w (ν : ℝ) => f ν * exp (w * ν)) (F' := fun w (ν : ℝ) => f ν * (exp (w * ν) * ν))
    (bound := fun ν => ‖f ν‖ * (Real.exp ((‖z‖ + 1) * R) * R))
    (Metric.ball_mem_nhds z one_pos) ?_ (integrable_cpt hf hc z) ?_ ?_ ?_ ?_).2.differentiableAt
  · exact .of_forall fun w => (by fun_prop : Continuous fun ν : ℝ => f ν * exp (w * ν)).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun ν : ℝ => f ν * (exp (z * ν) * ν)).aestronglyMeasurable
  · refine ae_of_all _ fun ν w hw => ?_
    by_cases hx : f ν = 0
    · simp [hx]
    · have hxR : |ν| ≤ R := by simpa using hR (subset_tsupport f hx)
      have hR0 : 0 ≤ R := (abs_nonneg _).trans hxR
      simp only [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
      have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
        have := norm_le_norm_add_norm_sub' w z
        rw [Metric.mem_ball, dist_eq_norm] at hw
        linarith
      refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_) hxR (abs_nonneg _)
        (Real.exp_nonneg _)) (norm_nonneg _)
      calc w.re * ν ≤ |w.re * ν| := le_abs_self _
        _ = |w.re| * |ν| := abs_mul _ _
        _ ≤ (‖z‖ + 1) * R := mul_le_mul ((abs_re_le_norm w).trans hw') hxR (abs_nonneg _) (by positivity)
  · exact (hf.integrable_of_hasCompactSupport hc).norm.mul_const _
  · refine ae_of_all _ fun ν w _ => ?_
    have h := ((hasDerivAt_id w).mul_const (ν : ℂ)).cexp.const_mul (f ν)
    simpa using h

theorem eta_integrable {α : ℂ} (h : 0 < α.re) :
    Integrable fun ν : ℝ => (η₀ ν : ℂ) * exp (α * ν) := by
  have hi : Integrable ((Set.Iic (1 : ℝ)).indicator fun ν => Real.exp (α.re * ν)) :=
    (integrableOn_exp_mul_Iic h 1).integrable_indicator measurableSet_Iic
  refine hi.mono' ?_ (ae_of_all _ fun ν => ?_)
  · have := (eta_smooth (n := 0)).continuous
    exact (by fun_prop : Continuous fun ν : ℝ => (η₀ ν : ℂ) * exp (α * ν)).aestronglyMeasurable
  · by_cases hν : ν ≤ 1
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 hν), norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (eta_mem ν)
    · rw [Set.indicator_of_notMem (by simpa using hν), eta_zero (le_of_not_ge hν)]
      simp

theorem eta_deriv (x : ℝ) : HasDerivAt (fun ν => (η₀ ν : ℂ)) (e₁ x) x :=
  ((eta_smooth (n := 1)).differentiable (by simp) x).hasDerivAt.ofReal_comp

theorem kk_eq_neg_hat_div {α : ℂ} (h : 0 < α.re) : kk α = -hat e₁ α / α := by
  have h0 : α ≠ 0 := fun e => by simp [e] at h
  have e : ∫ ν : ℝ, (η₀ ν : ℂ) * (α * exp (α * ν)) = -hat e₁ α := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun ν : ℝ => (η₀ ν : ℂ)) (u' := e₁) (v := fun ν : ℝ => exp (α * ν)) (v' := fun ν : ℝ => α * exp (α * ν))
    (fun x _ => eta_deriv x) (fun x _ => exp_hasDeriv α x)
    (((eta_integrable h).const_mul α).congr (ae_of_all _ fun x => mul_left_comm _ _ _))
    (integrable_cpt e₁_smooth.continuous e₁_supp α) (eta_integrable h)
  rw [eq_div_iff h0, ← e, kk, hat, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem hat_e₁_zero : -hat e₁ 0 = 1 := by
  have hs : Function.support e₁ ⊆ Set.Ioc (-1) 2 := by
    intro x hx
    by_contra hn
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    apply hx
    simp only [e₁, Complex.ofReal_eq_zero]
    rcases hn with hn | hn
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (1 : ℝ)), deriv_const]
      filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with y hy using eta_one (le_of_lt hy)
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)), deriv_const]
      filter_upwards [Ioi_mem_nhds (show 1 < x by linarith)] with y hy using eta_zero (le_of_lt hy)
  simp only [hat, zero_mul, exp_zero, mul_one]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => eta_deriv x)
      (e₁_smooth.continuous.intervalIntegrable _ _),
    eta_one (by norm_num : (-1 : ℝ) ≤ 0), eta_zero (by norm_num : (1 : ℝ) ≤ 2)]
  simp

theorem line_integrable {G : ℂ → ℂ} (hG : Continuous G) {σ K : ℝ} (hσ : 0 < σ)
    (hK : ∀ α : ℂ, |α.re| ≤ σ → ‖G α‖ ≤ K * (1 + ‖α‖) ^ (-((2 : ℕ) : ℝ))) :
    Integrable fun t : ℝ => G (σ + t * I) / (σ + t * I) := by
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  refine (integrable_inv_one_add_sq.const_mul (K / σ)).mono' ?_ (ae_of_all _ fun t => ?_)
  · refine (Continuous.div (by fun_prop) (by fun_prop) fun t e => ?_).aestronglyMeasurable
    have := hre t
    rw [e] at this
    simp at this
    linarith
  · have h := hK ((σ : ℂ) + t * I) (by rw [hre, abs_of_pos hσ])
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at h
    set n := ‖(σ : ℂ) + t * I‖
    have hn : σ ≤ n := by
      have := abs_re_le_norm ((σ : ℂ) + t * I)
      rw [hre, abs_of_pos hσ] at this
      exact this
    have ht : |t| ≤ n := by simpa using abs_im_le_norm ((σ : ℂ) + t * I)
    have hK0 : 0 ≤ K := by
      by_contra hk
      have : K * ((1 + n) ^ 2)⁻¹ < 0 := mul_neg_of_neg_of_pos (not_le.1 hk) (inv_pos.2 (by positivity))
      have := norm_nonneg (G ((σ : ℂ) + t * I))
      linarith
    rw [norm_div]
    refine (div_le_div₀ (mul_nonneg hK0 (by positivity)) h hσ hn).trans ?_
    rw [mul_div_right_comm]
    gcongr
    nlinarith [sq_abs t, abs_nonneg t]

theorem inversion {G : ℂ → ℂ} (hG : Continuous G) {σ K : ℝ} (hσ : 0 < σ)
    (hk : ∀ α : ℂ, 0 < α.re → kk α = G α / α)
    (hK : ∀ α : ℂ, |α.re| ≤ σ → ‖G α‖ ≤ K * (1 + ‖α‖) ^ (-((2 : ℕ) : ℝ))) (v : ℝ) :
    (η₀ v : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, exp (-((σ : ℂ) + t * I) * v) * kk (σ + t * I) := by
  set g : ℝ → ℂ := fun ν => (η₀ ν : ℂ) * exp ((σ : ℂ) * ν) with hg
  have hgi : Integrable g := eta_integrable (by simpa using hσ)
  have hgc : Continuous g := by
    have := (eta_smooth (n := 0)).continuous
    fun_prop
  have hF : ∀ y : ℝ, 𝓕 g y = kk (σ + ((-2 * Real.pi) * y : ℝ) * I) := fun y => by
    rw [Real.fourier_real_eq_integral_exp_smul, kk, hat]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hg, smul_eq_mul]
    rw [mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  have hli : Integrable fun t : ℝ => kk (σ + t * I) :=
    (line_integrable hG hσ hK).congr (ae_of_all _ fun t => (hk _ (by simpa using hσ)).symm)
  have hne : -2 * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
  have hFi : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun y : ℝ => kk (σ + ((-2 * Real.pi) * y : ℝ) * I) from funext hF]
    exact hli.comp_mul_left' hne
  have h := hgi.fourierInv_fourier_eq hFi (hgc.continuousAt (x := v))
  rw [Real.fourierInv_eq'] at h
  simp only [hF, smul_eq_mul] at h
  have e : ∫ y : ℝ, exp (((-2 * Real.pi * y * -v : ℝ) : ℂ) * I) * kk (σ + ((-2 * Real.pi) * y : ℝ) * I) = g v := by
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    congr 3
    push_cast
    ring
  have e2 := Measure.integral_comp_mul_left (fun t : ℝ => exp (-((t * v : ℝ) : ℂ) * I) * kk (σ + t * I)) (-2 * Real.pi)
  have e3 : g v = ((2 * Real.pi)⁻¹ : ℝ) • ∫ t : ℝ, exp (-((t * v : ℝ) : ℂ) * I) * kk (σ + t * I) := by
    rw [show (2 * Real.pi)⁻¹ = |(-2 * Real.pi)⁻¹| by simp [abs_of_pos Real.pi_pos], ← e2, ← e]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    congr 3
    push_cast
    ring
  calc (η₀ v : ℂ) = exp (-(σ : ℂ) * v) * g v := by
        simp only [hg]
        rw [mul_left_comm, ← exp_add]
        simp
    _ = _ := by
      rw [e3, Complex.real_smul, mul_left_comm, ← integral_const_mul]
      congr 1
      · push_cast; rfl
      · refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [← mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring

end ArtinGaloisProofs.A6Cut

namespace ArtinGalois.MeanValueTheory
open ArtinGaloisProofs.A6Cut ArtinGalois.AW

theorem cutKernelClaim_holds : CutKernelClaim :=
  ⟨fun α h => (kk_eq_neg_hat_div h).symm, (hat_diff e₁_smooth.continuous e₁_supp).neg, hat_e₁_zero,
    fun r b => decay' e₁_smooth e₁_supp r b⟩

theorem cutInt_holds : CutInt := by
  rintro ⟨h1, h2, h3, h4⟩
  have hk : ∀ α : ℂ, 0 < α.re → kk α = (fun β => -hat e₁ β) α / α := fun α h => (h1 α h).symm
  have hd : ∀ (r : ℕ) (b : ℝ), ∃ K, ∀ α : ℂ, |α.re| ≤ b →
      ‖(fun α => -hat e₁ α) α‖ ≤ K * (1 + ‖α‖) ^ (-(r : ℝ)) := fun r b => by
    obtain ⟨K, hK⟩ := h4 r b
    exact ⟨K, fun α hα => (norm_neg _).trans_le (hK α hα)⟩
  refine ⟨fun m σ hm hσ => ?_, _, h2, h3, hk, hd⟩
  obtain ⟨K, hK⟩ := hd 2 σ
  rw [inversion h2.continuous hσ hk hK (-Real.log m)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hm.ne'), ← Complex.ofReal_log hm.le]
  congr 2
  push_cast
  ring

end ArtinGalois.MeanValueTheory
