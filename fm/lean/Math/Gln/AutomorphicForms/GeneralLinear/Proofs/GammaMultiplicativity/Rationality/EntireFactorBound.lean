import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Rationality.EntireFactorPeriod

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityEntireFactor

theorem continuous_eval_cpow_neg {q : ℝ} (hq : 1 < q) (Q : ℂ[X]) : Continuous fun s : ℂ => Q.eval ((q : ℂ) ^ (-s)) :=
  Q.continuous.comp ((continuous_const_cpow₂ hq).comp continuous_neg)

theorem left (q : ℝ) (A B E e f : ℂ → ℂ) (Q : ℂ[X]) (K : ℕ) (r : ℝ) (hq : 1 < q) (hB : Differentiable ℂ B) (h0 : B ≠ 0)
    (hE : Differentiable ℂ E) (h : ∀ s, Q.eval ((q : ℂ) ^ (-s)) * A s = E s * B s) (hEe : ∀ s, E s = e ((q : ℂ) ^ (-s)))
    (hf : DifferentiableOn ℂ f (ball 0 r)) (h1 : ∀ s : ℂ, ‖(q : ℂ) ^ s‖ < r → f ((q : ℂ) ^ s) * B s = ((q : ℂ) ^ s) ^ K * A s)
    (y : ℂ) (hy : y ≠ 0) (hyr : ‖y‖ < r) : y ^ K * e y⁻¹ = Q.eval y⁻¹ * f y := by
  have hU : IsOpen {s : ℂ | ‖(q : ℂ) ^ s‖ < r} := isOpen_lt (continuous_const_cpow₂ hq).norm continuous_const
  have hc : ContinuousOn (fun s => Q.eval ((q : ℂ) ^ (-s)) * f ((q : ℂ) ^ s) - ((q : ℂ) ^ s) ^ K * E s) {s : ℂ | ‖(q : ℂ) ^ s‖ < r} := by
    refine ((continuous_eval_cpow_neg hq Q).continuousOn.mul (hf.continuousOn.comp (continuous_const_cpow₂ hq).continuousOn ?_)).sub
      (((continuous_const_cpow₂ hq).pow K).mul hE.continuous).continuousOn
    intro s hs; exact mem_ball_zero_iff.2 hs
  have k := cancel B hB h0 _ _ hU hc (fun s hs => by
    linear_combination (Q.eval ((q : ℂ) ^ (-s))) * h1 s hs + ((q : ℂ) ^ s) ^ K * h s)
  obtain ⟨s, s1, s2⟩ := surj hq y⁻¹ (inv_ne_zero hy)
  rw [inv_inv] at s2
  have := k s (by show ‖(q : ℂ) ^ s‖ < r; rw [s2]; exact hyr)
  simp only [s1, s2, hEe] at this
  linear_combination -this

theorem right (q : ℝ) (A B E e f' : ℂ → ℂ) (Q : ℂ[X]) (K' : ℕ) (r : ℝ) (hq : 1 < q) (hB : Differentiable ℂ B) (h0 : B ≠ 0)
    (hE : Differentiable ℂ E) (h : ∀ s, Q.eval ((q : ℂ) ^ (-s)) * A s = E s * B s) (hEe : ∀ s, E s = e ((q : ℂ) ^ (-s)))
    (hf : DifferentiableOn ℂ f' (ball 0 r))
    (h2 : ∀ s : ℂ, ‖(q : ℂ) ^ (-s)‖ < r → f' ((q : ℂ) ^ (-s)) * A s = ((q : ℂ) ^ (-s)) ^ K' * B s)
    (x : ℂ) (hx : x ≠ 0) (hxr : ‖x‖ < r) : f' x * e x = Q.eval x * x ^ K' := by
  have hX : Continuous fun s : ℂ => (q : ℂ) ^ (-s) := (continuous_const_cpow₂ hq).comp continuous_neg
  have hU : IsOpen {s : ℂ | ‖(q : ℂ) ^ (-s)‖ < r} := isOpen_lt hX.norm continuous_const
  have hc : ContinuousOn (fun s => f' ((q : ℂ) ^ (-s)) * E s - Q.eval ((q : ℂ) ^ (-s)) * ((q : ℂ) ^ (-s)) ^ K')
      {s : ℂ | ‖(q : ℂ) ^ (-s)‖ < r} := by
    refine ((hf.continuousOn.comp hX.continuousOn ?_).mul hE.continuous.continuousOn).sub
      ((continuous_eval_cpow_neg hq Q).mul (hX.pow K')).continuousOn
    intro s hs; exact mem_ball_zero_iff.2 hs
  have k := cancel B hB h0 _ _ hU hc (fun s hs => by
    linear_combination (-f' ((q : ℂ) ^ (-s))) * h s + (Q.eval ((q : ℂ) ^ (-s))) * h2 s hs)
  obtain ⟨s, s1, _⟩ := surj hq x hx
  have := k s (by show ‖(q : ℂ) ^ (-s)‖ < r; rw [s1]; exact hxr)
  simp only [s1, hEe] at this
  linear_combination this

theorem fne (q : ℝ) (A B f' : ℂ → ℂ) (K' : ℕ) (r : ℝ) (hr : 0 < r) (hq : 1 < q) (hB : Differentiable ℂ B) (h0 : B ≠ 0)
    (h2 : ∀ s : ℂ, ‖(q : ℂ) ^ (-s)‖ < r → f' ((q : ℂ) ^ (-s)) * A s = ((q : ℂ) ^ (-s)) ^ K' * B s) :
    ¬ ∀ᶠ x in 𝓝 (0 : ℂ), f' x = 0 := by
  intro hz
  obtain ⟨ρ, hρ, hz⟩ := Metric.eventually_nhds_iff_ball.1 hz
  have hX : Continuous fun s : ℂ => (q : ℂ) ^ (-s) := (continuous_const_cpow₂ hq).comp continuous_neg
  have hU : IsOpen {s : ℂ | ‖(q : ℂ) ^ (-s)‖ < min ρ r} := isOpen_lt hX.norm continuous_const
  have k := cancel B hB h0 (fun _ => 1) _ hU continuousOn_const (fun s hs => by
    have a := h2 s (lt_of_lt_of_le hs (min_le_right _ _))
    rw [hz _ (mem_ball_zero_iff.2 (lt_of_lt_of_le hs (min_le_left _ _))), zero_mul] at a
    rw [one_mul]
    exact (mul_eq_zero.1 a.symm).resolve_left (pow_ne_zero _ (xne hq _)))
  have hm : 0 < min ρ r := lt_min hρ hr
  obtain ⟨s, s1, _⟩ := surj hq ((min ρ r / 2 : ℝ) : ℂ) (by exact_mod_cast (half_pos hm).ne')
  exact one_ne_zero (k s (by
    show ‖(q : ℂ) ^ (-s)‖ < min ρ r
    rw [s1, norm_real, Real.norm_of_nonneg (half_pos hm).le]; exact half_lt_self hm))

theorem eventually_norm_mul_pow_le_near_zero (e f' : ℂ → ℂ) (Q : ℂ[X]) (K' : ℕ) (r : ℝ) (hr : 0 < r) (hf : DifferentiableOn ℂ f' (ball 0 r))
    (hne : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), f' x = 0) (hR : ∀ x : ℂ, x ≠ 0 → ‖x‖ < r → f' x * e x = Q.eval x * x ^ K') :
    ∃ (a : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 (0 : ℂ), x ≠ 0 → ‖e x‖ * ‖x‖ ^ a ≤ C := by
  obtain ⟨a, g, hg, hg0, hfg⟩ := (hf.analyticAt (ball_mem_nhds 0 hr)).exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  have hH : ContinuousAt (fun x => Q.eval x * x ^ K' / g x) 0 :=
    ((Q.continuous.mul (continuous_pow K')).continuousAt).div hg.continuousAt hg0
  refine ⟨a, ‖Q.eval 0 * 0 ^ K' / g 0‖ + 1, ?_⟩
  filter_upwards [hfg, hg.continuousAt.eventually_ne hg0, ball_mem_nhds (0 : ℂ) hr,
    hH.norm.eventually_lt continuousAt_const (lt_add_one _)] with x x1 x2 x3 x4 hx
  have k := hR x hx (mem_ball_zero_iff.1 x3)
  rw [x1, sub_zero, smul_eq_mul] at k
  have : e x * x ^ a = Q.eval x * x ^ K' / g x := by
    rw [eq_div_iff x2]; linear_combination k
  rw [← norm_pow, ← norm_mul, this]
  exact x4.le

theorem eventually_norm_comp_inv_le_mul_pow (e f : ℂ → ℂ) (Q : ℂ[X]) (K : ℕ) (r : ℝ) (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hL : ∀ y : ℂ, y ≠ 0 → ‖y‖ < r → y ^ K * e y⁻¹ = Q.eval y⁻¹ * f y) :
    ∃ (b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ y in 𝓝 (0 : ℂ), y ≠ 0 → ‖e y⁻¹‖ ≤ C * ‖y⁻¹‖ ^ b := by
  have hH : ContinuousAt (fun y => Q.reverse.eval y * f y) 0 :=
    Q.reverse.continuous.continuousAt.mul (hf.analyticAt (ball_mem_nhds 0 hr)).continuousAt
  refine ⟨K + Q.natDegree, ‖Q.reverse.eval 0 * f 0‖ + 1, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hr, hH.norm.eventually_lt continuousAt_const (lt_add_one _)] with y y1 y2 hy
  have k := hL y hy (mem_ball_zero_iff.1 y1)
  have hrev : Q.reverse.eval y * y⁻¹ ^ Q.natDegree = Q.eval y⁻¹ := by
    haveI := invertibleOfNonzero (inv_ne_zero hy)
    have t := eval₂_reverse_mul_pow (RingHom.id ℂ) y⁻¹ Q
    rw [invOf_eq_inv, inv_inv] at t
    exact t
  have : e y⁻¹ = (Q.reverse.eval y * f y) * y⁻¹ ^ (K + Q.natDegree) := by
    have h1 : y⁻¹ ^ K * y ^ K = 1 := by rw [← mul_pow, inv_mul_cancel₀ hy, one_pow]
    rw [← hrev] at k
    rw [pow_add]
    linear_combination (y⁻¹ ^ K) * k - (e y⁻¹) * h1
  rw [this, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right y2.le (by positivity)

end GeneralLinearForms.Proofs₂.RationalityEntireFactor
