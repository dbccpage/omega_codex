import Mathlib
section
open Complex MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CauchyKernelIntegral

theorem hol_int {D : Set ℂ} (hD : IsOpen D) (f : ℝ → ℂ → ℂ)
    (hd : ∀ t, DifferentiableOn ℂ (f t) D)
    (hm : ∀ z ∈ D, AEStronglyMeasurable (fun t => f t z) volume)
    (hb : ∀ z₀ ∈ D, ∃ M : ℝ → ℝ, Integrable M ∧ ∀ᶠ z in 𝓝 z₀, ∀ t, ‖f t z‖ ≤ M t) :
    DifferentiableOn ℂ (fun z => ∫ t, f t z) D := by
  intro z₀ hz₀
  obtain ⟨M, hMi, hM⟩ := hb z₀ hz₀
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hM.and (hD.mem_nhds hz₀))
  have hmem : ∀ y, dist y z₀ < r → y ∈ D := fun y hy => (h hy).2
  have hdat : ∀ t y, dist y z₀ < r → DifferentiableAt ℂ (f t) y := fun t y hy =>
    (hd t).differentiableAt (hD.mem_nhds (hmem y hy))
  have hm' : AEStronglyMeasurable (fun t => deriv (f t) z₀) volume := by
    let u : ℕ → ℂ := fun k => (r / 2 : ℝ) * (1 / ((k : ℂ) + 1))
    have hu0 : Tendsto (fun k : ℕ => 1 / ((k : ℂ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hun : ∀ k : ℕ, u k ≠ 0 := fun k => by
      refine mul_ne_zero (by exact_mod_cast (by positivity : r / 2 ≠ 0)) (one_div_ne_zero ?_)
      exact_mod_cast k.succ_ne_zero
    have hu : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hun⟩
      simpa [u] using hu0.const_mul ((r / 2 : ℝ) : ℂ)
    have hclose : ∀ k : ℕ, dist (z₀ + u k) z₀ < r := fun k => by
      have h1 : ‖1 / ((k : ℂ) + 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]
        have : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
          have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_natCast]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        exact (div_le_one (by linarith)).2 this
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      nlinarith [norm_nonneg (1 / ((k : ℂ) + 1))]
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k t => (u k)⁻¹ • (f t (z₀ + u k) - f t z₀))
      (fun k => ((hm _ (hmem _ (hclose k))).sub (hm _ hz₀)).const_smul (u k)⁻¹) (.of_forall fun t => ?_)
    exact (hdat t z₀ (by simpa using hr)).hasDerivAt.tendsto_slope_zero.comp hu
  have hz : dist z₀ z₀ < r := by simpa using hr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ (r / 2))
    (Metric.ball_mem_nhds _ (by positivity))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun y hy => hm y (hmem y hy))
    (.mono' hMi (hm _ hz₀) (.of_forall (h hz).1)) (F' := fun z t => deriv (f t) z) hm'
    (bound := fun t => M t / (r / 4)) (.of_forall fun t y hy => ?_) (hMi.div_const _)
    (.of_forall fun t y hy => ?_)).2.differentiableAt.differentiableWithinAt
  · have hy' := Metric.mem_ball.1 hy
    have hsub : Metric.closedBall y (r / 4) ⊆ D := fun w hw => by
      have := Metric.mem_closedBall.1 hw
      exact hmem w (by linarith [dist_triangle w y z₀])
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hd t).diffContOnCl_ball hsub) fun w hw => ?_
    have := Metric.mem_sphere.1 hw
    exact (h (by linarith [dist_triangle w y z₀] : dist w z₀ < r)).1 t
  · have hy' := Metric.mem_ball.1 hy
    exact (hdat t y (by linarith)).hasDerivAt

theorem poisson (α : ℝ) (hα : 0 < α) : Integrable (fun u : ℝ => α / (α ^ 2 + u ^ 2)) ∧
    ∫ u : ℝ, α / (α ^ 2 + u ^ 2) = Real.pi := by
  have e : ∀ u : ℝ, α / (α ^ 2 + u ^ 2) = α⁻¹ * (1 + (u / α) ^ 2)⁻¹ := fun u => by
    have : α ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp
  simp only [e]
  refine ⟨(integrable_inv_one_add_sq.comp_div hα.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2)⁻¹) α, integral_univ_inv_one_add_sq,
    abs_of_pos hα, smul_eq_mul]
  field_simp

theorem pair (α u : ℝ) (hα : 0 < α) : 1 / ((α : ℂ) + u * I) + 1 / ((α : ℂ) - u * I) = ((2 * (α / (α ^ 2 + u ^ 2)) : ℝ) : ℂ) := by
  have h1 : (α : ℂ) + u * I ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    linarith
  have h2 : (α : ℂ) - u * I ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    linarith
  have h3 : ((α : ℂ) ^ 2 + (u : ℂ) ^ 2) ≠ 0 := by
    have : α ^ 2 + u ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have e : ((α : ℂ) + u * I) * ((α : ℂ) - u * I) = (α : ℂ) ^ 2 + (u : ℂ) ^ 2 := by
    ring_nf
    rw [I_sq]
    ring
  rw [div_add_div _ _ h1 h2, e]
  push_cast
  field_simp
  ring

def K0 (α β u : ℝ) : ℂ := 1 / ((α : ℂ) + u * I) + 1 / ((β : ℂ) - u * I)

theorem K0_int (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : Integrable (K0 α β) := by
  have n1 : ∀ u : ℝ, (α : ℂ) + u * I ≠ 0 := fun u h => by
    have := congrArg re h
    simp at this
    linarith
  have n2 : ∀ u : ℝ, (β : ℂ) - u * I ≠ 0 := fun u h => by
    have := congrArg re h
    simp at this
    linarith
  have hc : Continuous (K0 α β) := by
    unfold K0
    refine (continuous_const.div (by fun_prop) n1).add (continuous_const.div (by fun_prop) n2)
  set c := min (α * β) 1 with hcdef
  have hc0 : 0 < c := lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul ((α + β) / c)) hc.aestronglyMeasurable
    (.of_forall fun u => ?_)
  have e : K0 α β u = ((α + β : ℝ) : ℂ) / (((α : ℂ) + u * I) * ((β : ℂ) - u * I)) := by
    unfold K0
    rw [div_add_div _ _ (n1 u) (n2 u)]
    push_cast
    ring
  have hl : α * β + u ^ 2 ≤ ‖((α : ℂ) + u * I) * ((β : ℂ) - u * I)‖ := by
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    simp [pow_two]
  have hcl : c * (1 + u ^ 2) ≤ α * β + u ^ 2 := by
    have h1 : c ≤ α * β := min_le_left _ _
    have h2 : c ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg u]
  have hp : 0 < 1 + u ^ 2 := by positivity
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have e2 : (α + β) / c * (1 + u ^ 2)⁻¹ = (α + β) / (c * (1 + u ^ 2)) := by field_simp
  rw [e2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem K0_val (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : ∫ u, K0 α β u = 2 * Real.pi := by
  have hi := K0_int α β hα hβ
  have e : ∀ u : ℝ, K0 α β u + K0 α β (-u) = ((2 * (α / (α ^ 2 + u ^ 2)) + 2 * (β / (β ^ 2 + u ^ 2)) : ℝ) : ℂ) := fun u => by
    have p1 := pair α u hα
    have p2 := pair β u hβ
    unfold K0
    push_cast at p1 p2 ⊢
    rw [← p1, ← p2]
    ring_nf
  have h2 : (∫ u, K0 α β u) + ∫ u, K0 α β (-u) = 2 * (2 * Real.pi) := by
    rw [← integral_add hi hi.comp_neg]
    simp only [e]
    rw [integral_complex_ofReal, integral_add (((poisson α hα).1).const_mul 2) (((poisson β hβ).1).const_mul 2),
      integral_const_mul, integral_const_mul, (poisson α hα).2, (poisson β hβ).2]
    push_cast
    ring
  rw [integral_neg_eq_self (K0 α β)] at h2
  linear_combination h2 / 2

theorem ker (a : ℝ) (s : ℂ) (hs : |s.re| < a) :
    Integrable (fun t : ℝ => 1 / ((a : ℂ) + t * I - s) - 1 / (-(a : ℂ) + t * I - s)) ∧
    ∫ t : ℝ, (1 / ((a : ℂ) + t * I - s) - 1 / (-(a : ℂ) + t * I - s)) = 2 * Real.pi := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have e : ∀ t : ℝ, 1 / ((a : ℂ) + t * I - s) - 1 / (-(a : ℂ) + t * I - s) = K0 (a - s.re) (a + s.re) (t - s.im) := fun t => by
    unfold K0
    have x1 : (a : ℂ) + t * I - s = ((a - s.re : ℝ) : ℂ) + ((t - s.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have x2 : -(a : ℂ) + t * I - s = -(((a + s.re : ℝ) : ℂ) - ((t - s.im : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
      ring
    rw [x1, x2]
    simp only [one_div, inv_neg]
    ring
  simp only [e]
  exact ⟨(K0_int _ _ (by linarith) (by linarith)).comp_sub_right _,
    by rw [integral_sub_right_eq_self (K0 (a - s.re) (a + s.re)) s.im, K0_val _ _ (by linarith) (by linarith)]⟩

end UnitaryWhittaker.CauchyKernelIntegral
end
end
section
open Complex MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CauchyKernelIntegral

def ln (α t : ℝ) : ℂ := (α : ℂ) + t * I

@[simp] theorem verticalLine_re (α t : ℝ) : (ln α t).re = α := by simp [ln]
@[simp] theorem verticalLine_im (α t : ℝ) : (ln α t).im = t := by simp [ln]
theorem continuous_verticalLine (α : ℝ) : Continuous (ln α) := by unfold ln; fun_prop

theorem verticalLine_sub_ne_zero {α : ℝ} (t : ℝ) {s : ℂ} (h : α ≠ s.re) : ln α t - s ≠ 0 := fun e => h (by
  have := congrArg re e
  simp at this
  linarith)

theorem kb {α δ : ℝ} (t : ℝ) {s : ℂ} (hδ : 0 < δ) (h : δ ≤ |α - s.re|) : ‖(ln α t - s)⁻¹‖ ≤ δ⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hδ (h.trans ?_)
  have := Complex.abs_re_le_norm (ln α t - s)
  simpa using this

theorem integrable_div_line_sub {F : ℝ → ℂ} (hF : Integrable F) {α δ : ℝ} {s : ℂ} (hδ : 0 < δ) (h : δ ≤ |α - s.re|) :
    Integrable (fun t => F t / (ln α t - s)) := by
  have hne : α ≠ s.re := fun e => by
    rw [e, sub_self, abs_zero] at h
    linarith
  refine Integrable.mono' (hF.norm.mul_const δ⁻¹) ?_ (.of_forall fun t => ?_)
  · simp only [div_eq_mul_inv]
    exact hF.1.mul (((continuous_verticalLine α).sub continuous_const).inv₀ fun t => verticalLine_sub_ne_zero t hne).aestronglyMeasurable
  · rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul_of_nonneg_left (kb t hδ h) (norm_nonneg _)

theorem norm_cauchyIntegral_le {F : ℝ → ℂ} (hF : Integrable F) {α δ : ℝ} {s : ℂ} (hδ : 0 < δ) (h : δ ≤ |α - s.re|) :
    ‖∫ t, F t / (ln α t - s)‖ ≤ (∫ t, ‖F t‖) * δ⁻¹ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hF.norm.mul_const _) (.of_forall fun t => ?_)
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul_of_nonneg_left (kb t hδ h) (norm_nonneg _)

theorem line_hol {F : ℝ → ℂ} (hF : Integrable F) (α : ℝ) {D : Set ℂ} (hD : IsOpen D) (hn : ∀ s ∈ D, s.re ≠ α) :
    DifferentiableOn ℂ (fun s => ∫ t, F t / (ln α t - s)) D := by
  refine hol_int hD (fun t s => F t / (ln α t - s)) (fun t s hs => ?_) (fun s hs => ?_) (fun s₀ hs₀ => ?_)
  · refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id) (verticalLine_sub_ne_zero t (hn s hs).symm)
  · have hp : 0 < |α - s.re| := abs_pos.2 (sub_ne_zero.2 (hn s hs).symm)
    exact (integrable_div_line_sub hF hp le_rfl).1
  · set δ := |α - s₀.re| / 2 with hδd
    have hp : 0 < |α - s₀.re| := abs_pos.2 (sub_ne_zero.2 (hn s₀ hs₀).symm)
    have hδ : 0 < δ := by positivity
    refine ⟨fun t => ‖F t‖ * δ⁻¹, hF.norm.mul_const _, ?_⟩
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs t
    rw [div_eq_mul_inv, norm_mul]
    refine mul_le_mul_of_nonneg_left (kb t hδ ?_) (norm_nonneg _)
    have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa using Complex.abs_re_le_norm (s - s₀)
    have h2 : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using hs
    have h3 : |α - s₀.re| ≤ |α - s.re| + |s.re - s₀.re| := by
      simpa using abs_sub_le α s.re s₀.re
    linarith

theorem norm_exp_sq (c : ℝ) (w : ℂ) : ‖exp ((c : ℂ) * w ^ 2)‖ = Real.exp (c * (w.re ^ 2 - w.im ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two]

theorem pl (G : ℂ → ℂ) (hG : Differentiable ℂ G) {a C C₂ : ℝ} (ha : 0 < a)
    (hl : ∀ w : ℂ, |w.re| = a → ‖G w‖ ≤ C * Real.exp (C * |w.im|))
    (hgr : ∀ w : ℂ, |w.re| ≤ a → ‖G w‖ ≤ C₂ * Real.exp (C₂ * w.im ^ 2)) :
    ∃ M : ℝ, ∀ w : ℂ, |w.re| ≤ a → ‖G w * exp (w ^ 2)‖ ≤ M * Real.exp (-(1 / 2) * w.im ^ 2) := by
  have hC₂ : 0 ≤ C₂ := by
    by_contra h
    push_neg at h
    have h0 := hgr 0 (by simpa using ha.le)
    have h1 := mul_neg_of_neg_of_pos h (Real.exp_pos (C₂ * (0 : ℂ).im ^ 2))
    linarith [norm_nonneg (G 0)]
  set f : ℂ → ℂ := fun w => G w * exp (((1 / 2 : ℝ) : ℂ) * w ^ 2) with hf
  have hfd : Differentiable ℂ f := hG.mul (by fun_prop)
  have hexp : ∀ w : ℂ, ‖exp (((1 / 2 : ℝ) : ℂ) * w ^ 2)‖ = Real.exp (1 / 2 * (w.re ^ 2 - w.im ^ 2)) := norm_exp_sq _
  set M₀ := |C| * Real.exp (a ^ 2 / 2 + C ^ 2 / 2) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hb : ∀ w : ℂ, |w.re| = a → ‖f w‖ ≤ M₀ := by
    intro w hw
    simp only [hf]
    rw [norm_mul, hexp]
    have h1 := hl w hw
    have hre : w.re ^ 2 = a ^ 2 := by rw [← sq_abs, hw]
    have hy : C * |w.im| + 1 / 2 * (w.re ^ 2 - w.im ^ 2) ≤ a ^ 2 / 2 + C ^ 2 / 2 := by
      rw [hre]
      nlinarith [sq_nonneg (C - |w.im|), sq_abs w.im]
    calc ‖G w‖ * Real.exp (1 / 2 * (w.re ^ 2 - w.im ^ 2))
        ≤ (|C| * Real.exp (C * |w.im|)) * Real.exp (1 / 2 * (w.re ^ 2 - w.im ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ = |C| * Real.exp (C * |w.im| + 1 / 2 * (w.re ^ 2 - w.im ^ 2)) := by rw [Real.exp_add]; ring
      _ ≤ M₀ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hy) (abs_nonneg _)
  have hstrip : ∀ w : ℂ, |w.re| ≤ a → ‖f w‖ ≤ M₀ := by
    intro w hw
    obtain ⟨h1, h2⟩ := abs_le.1 hw
    refine PhragmenLindelof.vertical_strip (a := -a) (b := a) hfd.diffContOnCl ?_
      (fun z hz => hb z (by rw [hz, abs_neg, abs_of_pos ha])) (fun z hz => hb z (by rw [hz, abs_of_pos ha])) h1 h2
    have hc : 0 < Real.pi / (4 * a) := by positivity
    refine ⟨Real.pi / (4 * a), ?_, 2 * C₂ / (Real.pi / (4 * a)) ^ 2, ?_⟩
    · rw [sub_neg_eq_add]
      exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    · refine Asymptotics.IsBigO.of_bound (C₂ * Real.exp (a ^ 2 / 2)) (eventually_inf_principal.2 (.of_forall fun z hz => ?_))
      set c := Real.pi / (4 * a) with hcd
      obtain ⟨z1, z2⟩ := hz
      have hza : |z.re| ≤ a := abs_le.2 ⟨z1.le, z2.le⟩
      have hre : z.re ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs z.re]
        exact pow_le_pow_left₀ (abs_nonneg _) hza 2
      have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg z.im))
      have hB : C₂ * z.im ^ 2 ≤ 2 * C₂ / c ^ 2 * Real.exp (c * |z.im|) := by
        have e : C₂ * z.im ^ 2 = 2 * C₂ / c ^ 2 * ((c * |z.im|) ^ 2 / 2) := by
          rw [mul_pow, sq_abs]
          field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg hc.le (abs_nonneg z.im)]
      simp only [hf]
      rw [norm_mul, hexp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc ‖G z‖ * Real.exp (1 / 2 * (z.re ^ 2 - z.im ^ 2))
          ≤ (C₂ * Real.exp (C₂ * z.im ^ 2)) * Real.exp (a ^ 2 / 2) := by
            refine mul_le_mul (hgr z hza) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
            nlinarith [sq_nonneg z.im]
        _ ≤ (C₂ * Real.exp (2 * C₂ / c ^ 2 * Real.exp (c * |z.im|))) * Real.exp (a ^ 2 / 2) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hB) hC₂) (Real.exp_pos _).le
        _ = _ := by ring
  refine ⟨M₀ * Real.exp (a ^ 2 / 2), fun w hw => ?_⟩
  have e : G w * exp (w ^ 2) = f w * exp (((1 / 2 : ℝ) : ℂ) * w ^ 2) := by
    simp only [hf]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : w.re ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs w.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [e, norm_mul, hexp]
  calc ‖f w‖ * Real.exp (1 / 2 * (w.re ^ 2 - w.im ^ 2))
      ≤ M₀ * Real.exp (a ^ 2 / 2 + -(1 / 2) * w.im ^ 2) :=
        mul_le_mul (hstrip w hw) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hM₀0
    _ = _ := by rw [Real.exp_add]; ring

end UnitaryWhittaker.CauchyKernelIntegral
end
end
section
open Complex MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CauchyKernelIntegral

theorem ker' (a : ℝ) (s : ℂ) (hs : |s.re| < a) :
    Integrable (fun t : ℝ => 1 / (ln a t - s) - 1 / (ln (-a) t - s)) ∧
    ∫ t : ℝ, (1 / (ln a t - s) - 1 / (ln (-a) t - s)) = 2 * Real.pi := by
  have e : ∀ t : ℝ, ln (-a) t = -(a : ℂ) + t * I := fun t => by simp [ln]
  simp only [e]
  exact ker a s hs

theorem strip_cauchy (g : ℂ → ℂ) (hg : Differentiable ℂ g) {a M : ℝ}
    (hM : ∀ w : ℂ, |w.re| ≤ a → ‖g w‖ ≤ M * Real.exp (-(1 / 2) * w.im ^ 2)) (s : ℂ) (hs : |s.re| < a) :
    (∫ t : ℝ, g (ln a t) / (ln a t - s)) - (∫ t : ℝ, g (ln (-a) t) / (ln (-a) t - s)) = 2 * Real.pi * g s := by
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have ha : 0 < a := lt_of_le_of_lt (abs_nonneg _) hs
  have hM0 : 0 ≤ M := by
    by_contra h
    have h0 := hM 0 (by simpa using ha.le)
    have h1 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos (-(1 / 2) * (0 : ℂ).im ^ 2))
    linarith [norm_nonneg (g 0)]
  set h := dslope g s with hh
  have hd : Differentiable ℂ h := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2 hg.differentiableOn
  have hsl : ∀ w, w ≠ s → h w = (g w - g s) / (w - s) := by
    intro w hw
    rw [hh, dslope_of_ne _ hw, slope_def_field]
  have iG : Integrable (fun t : ℝ => M * Real.exp (-(1 / 2) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M
  have iF : ∀ α : ℝ, |α| ≤ a → Integrable (fun t => g (ln α t)) := fun α hα =>
    Integrable.mono' iG (hg.continuous.comp (continuous_verticalLine α)).aestronglyMeasurable
      (.of_forall fun t => by simpa using hM (ln α t) (by simpa using hα))
  have d1 : 0 < a - s.re := by linarith
  have d2 : 0 < a + s.re := by linarith
  have P := integrable_div_line_sub (iF a (by rw [abs_of_pos ha])) d1 (le_abs_self _)
  have Q := integrable_div_line_sub (iF (-a) (by rw [abs_neg, abs_of_pos ha])) d2
    (by rw [show -a - s.re = -(a + s.re) by ring, abs_neg]; exact le_abs_self _)
  have n1 : ∀ t, ln a t ≠ s := fun t e => by
    have := congrArg re e
    simp at this
    linarith
  have n2 : ∀ t, ln (-a) t ≠ s := fun t e => by
    have := congrArg re e
    simp at this
    linarith
  obtain ⟨k1, k2⟩ := ker' a s hs
  have V : ∀ t : ℝ, h (ln a t) - h (ln (-a) t) = g (ln a t) / (ln a t - s) - g (ln (-a) t) / (ln (-a) t - s)
      - g s * (1 / (ln a t - s) - 1 / (ln (-a) t - s)) := fun t => by
    rw [hsl _ (n1 t), hsl _ (n2 t)]
    ring
  have iV : Integrable (fun t : ℝ => h (ln a t) - h (ln (-a) t)) := by
    simp only [V]
    exact (P.sub Q).sub (k1.const_mul _)
  have val : ∫ t : ℝ, (h (ln a t) - h (ln (-a) t)) = (∫ t : ℝ, g (ln a t) / (ln a t - s))
      - (∫ t : ℝ, g (ln (-a) t) / (ln (-a) t - s)) - g s * (2 * Real.pi) := by
    simp only [V]
    have PQ : Integrable (fun t : ℝ => g (ln a t) / (ln a t - s) - g (ln (-a) t) / (ln (-a) t - s)) := P.sub Q
    rw [integral_sub PQ (k1.const_mul _), integral_sub P Q, integral_const_mul, k2]
  have hT : Tendsto (fun T : ℝ => ∫ t in (-T)..T, (h (ln a t) - h (ln (-a) t))) atTop
      (𝓝 (∫ t : ℝ, (h (ln a t) - h (ln (-a) t)))) :=
    intervalIntegral_tendsto_integral iV tendsto_neg_atTop_atBot tendsto_id
  set Hz : ℝ → ℂ := fun T => ∫ x in (-a)..a, h (ln x T) with hHz
  have R : ∀ T : ℝ, I * ∫ t in (-T)..T, (h (ln a t) - h (ln (-a) t)) = Hz T - Hz (-T) := by
    intro T
    have R0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h ⟨-a, -T⟩ ⟨a, T⟩ hd.differentiableOn
    change (∫ x in (-a)..a, h (ln x (-T))) - (∫ x in (-a)..a, h (ln x T)) + I • (∫ y in (-T)..T, h (ln a y))
      - I • (∫ y in (-T)..T, h (ln (-a) y)) = 0 at R0
    have ii : ∫ t in (-T)..T, (h (ln a t) - h (ln (-a) t))
        = (∫ t in (-T)..T, h (ln a t)) - ∫ t in (-T)..T, h (ln (-a) t) :=
      intervalIntegral.integral_sub ((hd.continuous.comp (continuous_verticalLine a)).intervalIntegrable _ _)
        ((hd.continuous.comp (continuous_verticalLine (-a))).intervalIntegrable _ _)
    rw [ii]
    simp only [smul_eq_mul, hHz] at R0 ⊢
    linear_combination R0
  set Bd := M + ‖g s‖ with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hb : ∀ T : ℝ, |s.im| < |T| → ‖Hz T‖ ≤ Bd / (|T| - |s.im|) * (2 * a) := by
    intro T hT'
    have hp : 0 < |T| - |s.im| := by linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a) (f := fun x => h (ln x T))
      (C := Bd / (|T| - |s.im|)) (fun x hx => ?_)
    · rwa [show |a - -a| = 2 * a by rw [abs_of_pos (by linarith)]; ring] at this
    · have hxa : |x| ≤ a := by
        rw [uIoc_of_le (by linarith)] at hx
        exact abs_le.2 ⟨hx.1.le, hx.2⟩
      have hne : ln x T ≠ s := fun e => by
        have := congrArg im e
        simp at this
        rw [this] at hT'
        exact lt_irrefl _ hT'
      have h1 : |T| - |s.im| ≤ ‖ln x T - s‖ := by
        have := Complex.abs_im_le_norm (ln x T - s)
        simp only [sub_im, verticalLine_im] at this
        linarith [abs_sub_abs_le_abs_sub T s.im]
      have h2 : ‖g (ln x T)‖ ≤ M := by
        refine (hM _ (by simpa using hxa)).trans ?_
        have : Real.exp (-(1 / 2) * (ln x T).im ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (ln x T).im])
        nlinarith
      rw [hsl _ hne, norm_div]
      refine div_le_div₀ hBd0 ((norm_sub_le _ _).trans (by linarith)) hp h1
  have hE : Tendsto (fun T : ℝ => Hz T - Hz (-T)) atTop (𝓝 0) := by
    have hq : Tendsto (fun T : ℝ => 2 * (Bd * (2 * a)) / (T + -|s.im|)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id) _
    refine squeeze_zero_norm' ?_ hq
    filter_upwards [eventually_gt_atTop (|s.im|)] with T hTs
    have hTp : 0 < T := lt_of_le_of_lt (abs_nonneg _) hTs
    have e1 : |T| = T := abs_of_pos hTp
    have e2 : |(-T)| = T := by rw [abs_neg, e1]
    have b1 := hb T (by rwa [e1])
    have b2 := hb (-T) (by rwa [e2])
    rw [e1] at b1
    rw [e2] at b2
    have hp : 0 < T - |s.im| := by linarith
    calc ‖Hz T - Hz (-T)‖ ≤ ‖Hz T‖ + ‖Hz (-T)‖ := norm_sub_le _ _
      _ ≤ Bd / (T - |s.im|) * (2 * a) + Bd / (T - |s.im|) * (2 * a) := add_le_add b1 b2
      _ = _ := by rw [← sub_eq_add_neg]; ring
  have hlim : I * (∫ t : ℝ, (h (ln a t) - h (ln (-a) t))) = 0 := by
    refine tendsto_nhds_unique (hT.const_mul I) ?_
    simp only [R]
    exact hE
  have hz : ∫ t : ℝ, (h (ln a t) - h (ln (-a) t)) = 0 := by
    simpa [I_ne_zero] using hlim
  rw [val] at hz
  linear_combination hz

end UnitaryWhittaker.CauchyKernelIntegral
end
end
section
open Complex MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CauchyKernelIntegral

def GaussianDampedLineValue (α : ℝ) (E : ℂ → ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ := E (ln α t) z * exp ((ln α t) ^ 2)

def Phi (a : ℝ) (A B : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ := exp (-s ^ 2) / (2 * Real.pi) *
  ((∫ t, GaussianDampedLineValue a A z t / (ln a t - s)) - ∫ t, GaussianDampedLineValue (-a) B z t / (ln (-a) t - s))

theorem norm_mul_gaussian_le₂ (E : ℂ) (α t C : ℝ) (h : ‖E‖ ≤ C * Real.exp (C * |t|)) :
    ‖E * exp ((ln α t) ^ 2)‖ ≤ (|C| * Real.exp (α ^ 2 + C ^ 2 / 2)) * Real.exp (-(1 / 2) * t ^ 2) := by
  have e : ‖exp ((ln α t) ^ 2)‖ = Real.exp (α ^ 2 - t ^ 2) := by
    have := norm_exp_sq 1 (ln α t)
    simpa using this
  rw [norm_mul, e]
  have hy : C * |t| + (α ^ 2 - t ^ 2) ≤ (α ^ 2 + C ^ 2 / 2) + -(1 / 2) * t ^ 2 := by
    nlinarith [sq_nonneg (C - |t|), sq_abs t]
  calc ‖E‖ * Real.exp (α ^ 2 - t ^ 2) ≤ (|C| * Real.exp (C * |t|)) * Real.exp (α ^ 2 - t ^ 2) := by
        refine mul_le_mul_of_nonneg_right (h.trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ = |C| * Real.exp (C * |t| + (α ^ 2 - t ^ 2)) := by rw [Real.exp_add]; ring
    _ ≤ |C| * Real.exp ((α ^ 2 + C ^ 2 / 2) + -(1 / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hy) (abs_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

theorem iG (N : ℝ) : Integrable (fun t : ℝ => N * Real.exp (-(1 / 2) * t ^ 2)) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul N

theorem continuous_gaussianDampedLineValue {α : ℝ} {E : ℂ → ℂ → ℂ} {z : ℂ} (hc : Continuous fun t => E (ln α t) z) : Continuous (GaussianDampedLineValue α E z) := by
  unfold GaussianDampedLineValue
  exact hc.mul (Complex.continuous_exp.comp ((continuous_verticalLine α).pow 2))

theorem integrable_gaussianDampedLineValue {Ω : Set ℂ} {α : ℝ} {E : ℂ → ℂ → ℂ} (hc : ∀ z ∈ Ω, Continuous fun t => E (ln α t) z)
    (hdom : ∀ z₀ ∈ Ω, ∃ N : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ t, ‖GaussianDampedLineValue α E z t‖ ≤ N * Real.exp (-(1 / 2) * t ^ 2)) :
    ∀ z ∈ Ω, Integrable (GaussianDampedLineValue α E z) := fun z hz => by
  obtain ⟨N, hN⟩ := hdom z hz
  exact Integrable.mono' (iG N) (continuous_gaussianDampedLineValue (hc z hz)).aestronglyMeasurable (.of_forall hN.self_of_nhds)

theorem differentiableOn_cauchyIntegral {Ω : Set ℂ} (hΩ : IsOpen Ω) {α : ℝ} {E : ℂ → ℂ → ℂ} (hE : ∀ t, DifferentiableOn ℂ (E (ln α t)) Ω)
    (hc : ∀ z ∈ Ω, Continuous fun t => E (ln α t) z)
    (hdom : ∀ z₀ ∈ Ω, ∃ N : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ t, ‖GaussianDampedLineValue α E z t‖ ≤ N * Real.exp (-(1 / 2) * t ^ 2))
    {s : ℂ} (hs : s.re ≠ α) : DifferentiableOn ℂ (fun z => ∫ t, GaussianDampedLineValue α E z t / (ln α t - s)) Ω := by
  have hp : 0 < |α - s.re| := abs_pos.2 (sub_ne_zero.2 hs.symm)
  refine hol_int hΩ (fun t z => GaussianDampedLineValue α E z t / (ln α t - s)) (fun t => ?_) (fun z hz => ?_) (fun z₀ hz₀ => ?_)
  · unfold GaussianDampedLineValue
    exact ((hE t).mul_const _).div_const _
  · exact (integrable_div_line_sub (integrable_gaussianDampedLineValue hc hdom z hz) hp le_rfl).1
  · obtain ⟨N, hN⟩ := hdom z₀ hz₀
    refine ⟨fun t => (N * Real.exp (-(1 / 2) * t ^ 2)) * |α - s.re|⁻¹, (iG N).mul_const _, ?_⟩
    filter_upwards [hN] with z hz t
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hz t) (kb t hp le_rfl) (norm_nonneg _) ((norm_nonneg _).trans (hz t))

theorem cb {C K : ℝ} (t : ℝ) (h1 : 1 ≤ K) (h2 : |C| * Real.exp (C ^ 2) ≤ K) :
    C * Real.exp (C * |t|) ≤ K * Real.exp (K * t ^ 2) := by
  have hy : C * |t| ≤ C ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg (C - |t|), sq_abs t, sq_nonneg C, sq_nonneg t]
  calc C * Real.exp (C * |t|) ≤ |C| * Real.exp (C * |t|) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (C ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hy) (abs_nonneg _)
    _ = (|C| * Real.exp (C ^ 2)) * Real.exp (t ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ K * Real.exp (K * t ^ 2) := mul_le_mul h2 (Real.exp_le_exp.2 (by nlinarith [sq_nonneg t]))
        (Real.exp_pos _).le (by linarith)

theorem neg_verticalLine_neg (a t : ℝ) : -ln a (-t) = ln (-a) t := by
  simp [ln]
  ring

section core
variable {Ω V : Set ℂ} {x : ℝ} {A B : ℂ → ℂ → ℂ}

theorem phi_eq (h3 : ∀ a b : ℝ, x < a → ∀ p₀ ∈ Ω, ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖A s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖B (-s) p‖ ≤ C * Real.exp (C * |s.im|))
    {a : ℝ} (hxa : x < a) (ha : 0 < a) (hxa' : -a < -x) {z : ℂ} (hz : z ∈ Ω) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGe : ∀ s : ℂ, (x < s.re → G s = A s z) ∧ (s.re < -x → G s = B s z))
    (hGb : ∀ b : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ b → ‖G s‖ ≤ C * Real.exp (C * s.im ^ 2))
    {s : ℂ} (hs : |s.re| < a) : Phi a A B s z = G s := by
  obtain ⟨C, hC⟩ := h3 a a hxa z hz
  obtain ⟨C₂, hC₂⟩ := hGb a
  have hl : ∀ w : ℂ, |w.re| = a → ‖G w‖ ≤ C * Real.exp (C * |w.im|) := by
    intro w hw
    rcases (abs_eq ha.le).1 hw with e | e
    · rw [(hGe w).1 (by rw [e]; exact hxa)]
      exact (hC.self_of_nhds w e.ge e.le).1
    · rw [(hGe w).2 (by rw [e]; exact hxa')]
      have := (hC.self_of_nhds (-w) (by simp [e]) (by simp [e])).2
      simpa using this
  obtain ⟨M, hM⟩ := pl G hG ha hl hC₂
  have sc : (∫ t : ℝ, G (ln a t) * exp ((ln a t) ^ 2) / (ln a t - s))
      - (∫ t : ℝ, G (ln (-a) t) * exp ((ln (-a) t) ^ 2) / (ln (-a) t - s)) = 2 * Real.pi * (G s * exp (s ^ 2)) :=
    strip_cauchy (fun w => G w * exp (w ^ 2)) (hG.mul (by fun_prop)) hM s hs
  have e1 : ∀ t, GaussianDampedLineValue a A z t = G (ln a t) * exp ((ln a t) ^ 2) := fun t => by
    rw [GaussianDampedLineValue, (hGe _).1 (by simpa using hxa)]
  have e2 : ∀ t, GaussianDampedLineValue (-a) B z t = G (ln (-a) t) * exp ((ln (-a) t) ^ 2) := fun t => by
    rw [GaussianDampedLineValue, (hGe _).2 (by simpa using hxa')]
  simp only [Phi, e1, e2]
  rw [sc]
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hee : exp (-s ^ 2) * exp (s ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp
  linear_combination (G s) * hee

end core

end UnitaryWhittaker.CauchyKernelIntegral
end
end
section
open Complex MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CauchyKernelIntegral

theorem core {Ω V : Set ℂ} {x : ℝ} {A B : ℂ → ℂ → ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hVo : IsOpen V)
    (hVn : V.Nonempty) (hVΩ : V ⊆ Ω)
    (h1 : ∀ p ∈ Ω, DifferentiableOn ℂ (A · p) {s | x < s.re} ∧ DifferentiableOn ℂ (B · p) {s | s.re < -x})
    (h2 : ∀ s : ℂ, (x < s.re → DifferentiableOn ℂ (A s) Ω) ∧ (s.re < -x → DifferentiableOn ℂ (B s) Ω))
    (h3 : ∀ a b : ℝ, x < a → ∀ p₀ ∈ Ω, ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖A s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖B (-s) p‖ ≤ C * Real.exp (C * |s.im|))
    (h4 : ∀ p ∈ V, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ s : ℂ, (x < s.re → G s = A s p) ∧ (s.re < -x → G s = B s p)) ∧
      ∀ b : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ b → ‖G s‖ ≤ C * Real.exp (C * s.im ^ 2)) :
    ∀ p ∈ Ω, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ s : ℂ, (x < s.re → G s = A s p) ∧ (s.re < -x → G s = B s p)) ∧
      ∀ b : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ b → ‖G s‖ ≤ C * Real.exp (C * s.im ^ 2) := by
  set a := |x| + 1 with hadef
  have hax : |x| < a := by linarith
  have ha : 0 < a := by linarith [abs_nonneg x]
  have hxa : x < a := lt_of_le_of_lt (le_abs_self x) hax
  have hxa' : -a < -x := by linarith [neg_abs_le x]
  have reA : ∀ t, x < (ln a t).re := fun t => by simpa using hxa
  have reB : ∀ t, (ln (-a) t).re < -x := fun t => by simpa using hxa'
  have cA : ∀ z ∈ Ω, Continuous fun t => A (ln a t) z := fun z hz =>
    (h1 z hz).1.continuousOn.comp_continuous (continuous_verticalLine a) reA
  have cB : ∀ z ∈ Ω, Continuous fun t => B (ln (-a) t) z := fun z hz =>
    (h1 z hz).2.continuousOn.comp_continuous (continuous_verticalLine (-a)) reB
  have dA : ∀ z₀ ∈ Ω, ∃ N : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ t, ‖GaussianDampedLineValue a A z t‖ ≤ N * Real.exp (-(1 / 2) * t ^ 2) := fun z₀ hz₀ => by
    obtain ⟨C, hC⟩ := h3 a a hxa z₀ hz₀
    refine ⟨|C| * Real.exp (a ^ 2 + C ^ 2 / 2), ?_⟩
    filter_upwards [hC] with z hz t
    refine norm_mul_gaussian_le₂ _ a t C ?_
    simpa using (hz (ln a t) (by simp) (by simp)).1
  have dB : ∀ z₀ ∈ Ω, ∃ N : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ t, ‖GaussianDampedLineValue (-a) B z t‖ ≤ N * Real.exp (-(1 / 2) * t ^ 2) := fun z₀ hz₀ => by
    obtain ⟨C, hC⟩ := h3 a a hxa z₀ hz₀
    refine ⟨|C| * Real.exp ((-a) ^ 2 + C ^ 2 / 2), ?_⟩
    filter_upwards [hC] with z hz t
    refine norm_mul_gaussian_le₂ _ (-a) t C ?_
    have := (hz (ln a (-t)) (by simp) (by simp)).2
    rw [neg_verticalLine_neg] at this
    simpa using this
  have iA := integrable_gaussianDampedLineValue cA dA
  have iB := integrable_gaussianDampedLineValue cB dB
  have ne1 : ∀ s : ℂ, |s.re| < a → s.re ≠ a := fun s hs => (abs_lt.1 hs).2.ne
  have ne2 : ∀ s : ℂ, |s.re| < a → s.re ≠ -a := fun s hs => (abs_lt.1 hs).1.ne'
  have hz : ∀ s : ℂ, |s.re| < a → DifferentiableOn ℂ (Phi a A B s) Ω := fun s hs =>
    ((differentiableOn_cauchyIntegral hΩ (fun t => (h2 _).1 (reA t)) cA dA (ne1 s hs)).sub
      (differentiableOn_cauchyIntegral hΩ (fun t => (h2 _).2 (reB t)) cB dB (ne2 s hs))).const_mul _
  have hSo : IsOpen {s : ℂ | |s.re| < a} := isOpen_lt (continuous_abs.comp continuous_re) continuous_const
  have hsd : ∀ z ∈ Ω, DifferentiableOn ℂ (fun s => Phi a A B s z) {s : ℂ | |s.re| < a} := fun z hzΩ => by
    unfold Phi
    refine DifferentiableOn.mul (Differentiable.differentiableOn (by fun_prop)) ?_
    exact (line_hol (iA z hzΩ) a hSo ne1).sub (line_hol (iB z hzΩ) (-a) hSo ne2)
  obtain ⟨z₀, hz₀⟩ := hVn
  have eA : ∀ s : ℂ, |s.re| < a → x < s.re → ∀ z ∈ Ω, Phi a A B s z = A s z := fun s hs hx =>
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hz s hs).analyticOnNhd hΩ) (((h2 s).1 hx).analyticOnNhd hΩ)
      hc (hVΩ hz₀) (Filter.eventually_of_mem (hVo.mem_nhds hz₀) fun z hzV => by
        obtain ⟨G, hG, hGe, hGb⟩ := h4 z hzV
        rw [phi_eq h3 hxa ha hxa' (hVΩ hzV) hG hGe hGb hs, (hGe s).1 hx])
  have eB : ∀ s : ℂ, |s.re| < a → s.re < -x → ∀ z ∈ Ω, Phi a A B s z = B s z := fun s hs hx =>
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hz s hs).analyticOnNhd hΩ) (((h2 s).2 hx).analyticOnNhd hΩ)
      hc (hVΩ hz₀) (Filter.eventually_of_mem (hVo.mem_nhds hz₀) fun z hzV => by
        obtain ⟨G, hG, hGe, hGb⟩ := h4 z hzV
        rw [phi_eq h3 hxa ha hxa' (hVΩ hzV) hG hGe hGb hs, (hGe s).2 hx])
  intro z hzΩ
  set Gf : ℂ → ℂ := fun s => if |s.re| < a then Phi a A B s z else if 0 < s.re then A s z else B s z with hGf
  have gA : ∀ s : ℂ, x < s.re → Gf s = A s z := fun s hx => by
    simp only [hGf]
    split_ifs with c1 c2
    · exact eA s c1 hx z hzΩ
    · rfl
    · exfalso
      rcases le_abs.1 (not_lt.1 c1) with h | h
      · linarith
      · linarith [neg_abs_le x]
  have gB : ∀ s : ℂ, s.re < -x → Gf s = B s z := fun s hx => by
    simp only [hGf]
    split_ifs with c1 c2
    · exact eB s c1 hx z hzΩ
    · exfalso
      rcases le_abs.1 (not_lt.1 c1) with h | h
      · linarith [neg_abs_le x]
      · linarith
    · rfl
  have oA : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const continuous_re
  have oB : IsOpen {s : ℂ | s.re < -x} := isOpen_lt continuous_re continuous_const
  refine ⟨Gf, fun s => ?_, fun s => ⟨gA s, gB s⟩, fun b => ?_⟩
  · by_cases c : |s.re| < a
    · refine (((hsd z hzΩ).differentiableAt (hSo.mem_nhds c))).congr_of_eventuallyEq ?_
      filter_upwards [hSo.mem_nhds c] with w hw
      simp only [hGf, if_pos (show |w.re| < a from hw)]
    · rcases le_abs.1 (not_lt.1 c) with h | h
      · have hs : x < s.re := by linarith
        refine (((h1 z hzΩ).1.differentiableAt (oA.mem_nhds hs))).congr_of_eventuallyEq ?_
        filter_upwards [oA.mem_nhds hs] with w hw
        exact gA w hw
      · have hs : s.re < -x := by linarith
        refine (((h1 z hzΩ).2.differentiableAt (oB.mem_nhds hs))).congr_of_eventuallyEq ?_
        filter_upwards [oB.mem_nhds hs] with w hw
        exact gB w hw
  · obtain ⟨C, hC⟩ := h3 (|x| + 1 / 2) b (by linarith [le_abs_self x]) z hzΩ
    have hC' := hC.self_of_nhds
    set J := ∫ t, ‖GaussianDampedLineValue a A z t‖ with hJ
    set J' := ∫ t, ‖GaussianDampedLineValue (-a) B z t‖ with hJ'
    have hJ0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
    have hJ0' : 0 ≤ J' := integral_nonneg fun _ => norm_nonneg _
    set K := 1 + 2 * (J + J') + |C| * Real.exp (C ^ 2) with hK
    have hCK : 0 ≤ |C| * Real.exp (C ^ 2) := by positivity
    refine ⟨K, fun s hs => ?_⟩
    by_cases c1 : s.re ≤ -(|x| + 1 / 2)
    · have hx : s.re < -x := by linarith [le_abs_self x]
      rw [gB s hx]
      have := (hC' (-s) (by simp; linarith) (by simp; linarith [(abs_le.1 hs).1])).2
      rw [neg_neg] at this
      refine this.trans ?_
      rw [neg_im, abs_neg]
      exact cb _ (by linarith) (by linarith)
    by_cases c2 : |x| + 1 / 2 ≤ s.re
    · have hx : x < s.re := by linarith [le_abs_self x]
      rw [gA s hx]
      refine (hC' s c2 (abs_le.1 hs).2).1.trans ?_
      exact cb _ (by linarith) (by linarith)
    have c1' : -(|x| + 1 / 2) < s.re := not_le.1 c1
    have c2' : s.re < |x| + 1 / 2 := not_le.1 c2
    have hsa : |s.re| < a := abs_lt.2 ⟨by linarith, by linarith⟩
    have gP : Gf s = Phi a A B s z := by simp only [hGf, if_pos hsa]
    rw [gP]
    have k1 := norm_cauchyIntegral_le (iA z hzΩ) (δ := 1 / 2) (α := a) (s := s) (by norm_num)
      (by refine le_trans ?_ (le_abs_self _); linarith)
    have k2 := norm_cauchyIntegral_le (iB z hzΩ) (δ := 1 / 2) (α := -a) (s := s) (by norm_num)
      (by refine le_trans ?_ (neg_le_abs _); linarith)
    have hex : ‖exp (-s ^ 2)‖ ≤ Real.exp (s.im ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      simp [pow_two]
      nlinarith [mul_self_nonneg s.re]
    have hpi : ‖((2 : ℂ) * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hexp1 : Real.exp (s.im ^ 2) ≤ Real.exp (K * s.im ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have : 1 ≤ K := by linarith
      nlinarith [sq_nonneg s.im]
    simp only [Phi]
    rw [norm_mul, norm_div, hpi]
    have hsub := norm_sub_le (∫ t, GaussianDampedLineValue a A z t / (ln a t - s)) (∫ t, GaussianDampedLineValue (-a) B z t / (ln (-a) t - s))
    have hI : ‖(∫ t, GaussianDampedLineValue a A z t / (ln a t - s)) - ∫ t, GaussianDampedLineValue (-a) B z t / (ln (-a) t - s)‖ ≤ K := by
      norm_num at k1 k2
      linarith
    have hK0 : 0 ≤ K := by linarith
    calc ‖exp (-s ^ 2)‖ / (2 * Real.pi) * _ ≤ Real.exp (K * s.im ^ 2) * K := by
          refine mul_le_mul ?_ hI (norm_nonneg _) (Real.exp_pos _).le
          exact (div_le_self (norm_nonneg _) hpi1).trans (hex.trans hexp1)
      _ = _ := mul_comm _ _

end UnitaryWhittaker.CauchyKernelIntegral
end
end
