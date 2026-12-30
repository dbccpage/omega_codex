import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntermediateSteps
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.DeterminantLineShift
open ArtinGalois.AW

theorem integrable_mul_exp {η : ℝ → ℂ} (hc : Continuous η) (hs : HasCompactSupport η) (w : ℂ) :
    Integrable fun ν : ℝ => η ν * exp (w * ν) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_right

theorem hat_differentiable {η : ℝ → ℂ} (hc : Continuous η) (hs : HasCompactSupport η) :
    Differentiable ℂ (hat η) := by
  intro z₀
  have hb : Integrable fun ν : ℝ => ‖η ν‖ * (|ν| * Real.exp ((‖z₀‖ + 1) * |ν|)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.norm.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (ν : ℝ) => η ν * exp (z * ν)) (F' := fun z (ν : ℝ) => η ν * (exp (z * ν) * ν))
    (Metric.ball_mem_nhds z₀ one_pos) ?_ (integrable_mul_exp hc hs z₀) ?_ ?_ hb ?_).2.differentiableAt
  · exact Eventually.of_forall fun z => (integrable_mul_exp hc hs z).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun ν : ℝ => η ν * (exp (z₀ * ν) * ν)).aestronglyMeasurable
  · refine Eventually.of_forall fun ν z hz => ?_
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      mul_comm (Real.exp _) |ν|]
    gcongr
    have hle : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_sub_norm_le z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    calc (z * ν).re = z.re * ν := by simp
      _ ≤ |z.re| * |ν| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (‖z₀‖ + 1) * |ν| := by gcongr; exact (Complex.abs_re_le_norm z).trans hle
  · refine Eventually.of_forall fun ν z _ => ?_
    simpa using (((hasDerivAt_id z).mul_const (ν : ℂ)).cexp.const_mul (η ν))

theorem hat_deriv {η : ℝ → ℂ} (h1 : ContDiff ℝ 1 η) (hs : HasCompactSupport η) (w : ℂ) :
    hat (deriv η) w = -w * hat η w := by
  have hu : ∀ x : ℝ, HasDerivAt (fun ν : ℝ => exp (w * ν)) (w * exp (w * x)) x := fun x => by
    simpa [mul_comm] using (((hasDerivAt_id (x : ℂ)).const_mul w).cexp.comp_ofReal)
  have hd : Continuous (deriv η) := h1.continuous_deriv le_rfl
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun ν : ℝ => exp (w * ν))
    (u' := fun ν : ℝ => w * exp (w * ν)) (v := η) (v' := deriv η)
    (fun x _ => hu x) (fun x _ => ((h1.differentiable one_ne_zero) x).hasDerivAt)
    (Continuous.integrable_of_hasCompactSupport
      (by have := h1.continuous; fun_prop) hs.deriv.mul_left)
    (Continuous.integrable_of_hasCompactSupport
      (by have := h1.continuous; fun_prop) hs.mul_left)
    (Continuous.integrable_of_hasCompactSupport
      (by have := h1.continuous; fun_prop) hs.mul_left)
  unfold hat
  calc ∫ ν : ℝ, deriv η ν * exp (w * ν) = ∫ ν : ℝ, exp (w * ν) * deriv η ν := by
        congr 1; funext ν; ring
    _ = -∫ ν : ℝ, w * exp (w * ν) * η ν := key
    _ = -w * ∫ ν : ℝ, η ν * exp (w * ν) := by
        rw [neg_mul, ← integral_const_mul]; congr 2; funext ν; ring

theorem hat_iteratedDeriv (w : ℂ) : ∀ (m : ℕ) (η : ℝ → ℂ), ContDiff ℝ m η → HasCompactSupport η →
    hat (iteratedDeriv m η) w = (-w) ^ m * hat η w
  | 0, η, _, _ => by simp
  | m + 1, η, h, hs => by
    have h' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) η := by exact_mod_cast h
    rw [iteratedDeriv_succ', hat_iteratedDeriv w m (deriv η) (contDiff_succ_iff_deriv.mp h').2.2 hs.deriv,
      hat_deriv (h'.of_le le_add_self) hs]
    ring

def LineShiftDecayConstant (h r : ℕ) : ℝ := 2 ^ r * (2 * (2 * h * Real.exp h))

theorem zero_le_Kd (h r : ℕ) : 0 ≤ LineShiftDecayConstant h r := by unfold LineShiftDecayConstant; positivity

theorem hat_decay {h r : ℕ} {η : ℝ → ℂ} (hT : ArtinGalois.HankelTransformContinuation.Test h r 1 η) (w : ℂ)
    (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) : ‖hat η w‖ * (1 + ‖w‖) ^ r ≤ LineShiftDecayConstant h r := by
  obtain ⟨hc, hsup, hb⟩ := hT
  have hs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport η).trans hsup)
  have hm : ∀ m ≤ r, ‖hat (iteratedDeriv m η) w‖ ≤ 2 * h * Real.exp h := by
    intro m hm
    have hz : ∀ ν : ℝ, ν ∉ Set.Icc (-(h : ℝ)) h → iteratedDeriv m η ν * exp (w * ν) = 0 := by
      intro ν hν
      have he : η =ᶠ[𝓝 ν] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp fun hh => hν (hsup hh)
      rw [he.iteratedDeriv_eq m]
      simp
    unfold hat
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (norm_setIntegral_le_of_norm_le_const (C := Real.exp h) measure_Icc_lt_top
      fun ν hν => ?_).trans (le_of_eq ?_)
    · rw [norm_mul, Complex.norm_exp, ← one_mul (Real.exp (h : ℝ))]
      gcongr
      · exact hb m hm ν
      · simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        rcases le_total ν 0 with h2 | h2
        · nlinarith [hν.1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
        · nlinarith [hν.2, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    · rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by
        have := (Nat.cast_nonneg h : (0 : ℝ) ≤ h); linarith)]
      ring
  have hA := hm 0 (Nat.zero_le r)
  have hB := hm r le_rfl
  rw [hat_iteratedDeriv w r η hc hs, norm_mul, norm_pow, norm_neg] at hB
  rw [iteratedDeriv_zero] at hA
  have hp : (1 + ‖w‖) ^ r ≤ 2 ^ r * (1 + ‖w‖ ^ r) := by
    refine (add_pow_le zero_le_one (norm_nonneg w) r).trans ?_
    rw [one_pow]
    gcongr
    · exact one_le_two
    · exact Nat.sub_le r 1
  calc ‖hat η w‖ * (1 + ‖w‖) ^ r ≤ ‖hat η w‖ * (2 ^ r * (1 + ‖w‖ ^ r)) := by gcongr
    _ = 2 ^ r * (‖hat η w‖ + ‖w‖ ^ r * ‖hat η w‖) := by ring
    _ ≤ LineShiftDecayConstant h r := by unfold LineShiftDecayConstant; gcongr; linarith

theorem line_shift (g : ℂ → ℂ) (a b M : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn g {w | a ≤ w.re ∧ w.re ≤ b})
    (hd : DifferentiableOn ℂ g {w | a < w.re ∧ w.re < b})
    (hb : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖g w‖ ≤ M * (1 + w.im ^ 2)⁻¹) :
    ∫ t : ℝ, g (b + t * I) = ∫ t : ℝ, g (a + t * I) := by
  have hl : ∀ x ∈ Set.Icc a b, Integrable fun t : ℝ => g (x + t * I) := by
    intro x hx
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M)
      ((hc.comp_continuous (by fun_prop) fun t => by simpa using hx).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    simpa using hb (x + t * I) (by simpa using hx.1) (by simpa using hx.2)
  have hrect : ∀ R : ℝ, 0 ≤ R →
      I * (∫ t in (-R)..R, g (b + t * I)) - I * (∫ t in (-R)..R, g (a + t * I)) =
        (∫ x in a..b, g (x + R * I)) - ∫ x in a..b, g (x + (-R : ℝ) * I) := by
    intro R hR
    have e := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
      ⟨a, -R⟩ ⟨b, R⟩ (hc.mono ?_) (hd.mono ?_)
    · simp only [smul_eq_mul] at e
      linear_combination e
    · intro w hw
      rw [mem_reProdIm, Set.uIcc_of_le hab] at hw
      exact hw.1
    · intro w hw
      rw [mem_reProdIm] at hw
      simpa [min_eq_left hab, max_eq_right hab] using hw.1
  have hz : ∀ s : ℝ, |s| = 1 → Tendsto (fun R : ℝ => ∫ x in a..b, g (x + (s * R : ℝ) * I)) atTop (𝓝 0) := by
    intro s hs
    refine squeeze_zero_norm (a := fun R : ℝ => M * (1 + R ^ 2)⁻¹ * |b - a|) (fun R => ?_) ?_
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le hab] at hx
      have e2 : (s * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs s, hs]; simp
      have := hb (x + (s * R : ℝ) * I) (by simpa using hx.1.le) (by simpa using hx.2)
      simpa [e2] using this
    · have : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
      simpa using (this.const_mul M).mul_const |b - a|
  have t1 := ((intervalIntegral_tendsto_integral (hl b ⟨hab, le_rfl⟩) tendsto_neg_atTop_atBot
      tendsto_id).const_mul I).sub
    ((intervalIntegral_tendsto_integral (hl a ⟨le_rfl, hab⟩) tendsto_neg_atTop_atBot
      tendsto_id).const_mul I)
  have t2 : Tendsto (fun R : ℝ => (∫ x in a..b, g (x + R * I)) - ∫ x in a..b, g (x + (-R : ℝ) * I))
      atTop (𝓝 0) := by
    simpa using (hz 1 (by simp)).sub (hz (-1) (by simp))
  have t3 := tendsto_nhds_unique (t1.congr' ?_) t2
  · rwa [sub_eq_zero, mul_right_inj' I_ne_zero] at t3
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact hrect R hR

end ArtinGaloisProofs.DeterminantLineShift
