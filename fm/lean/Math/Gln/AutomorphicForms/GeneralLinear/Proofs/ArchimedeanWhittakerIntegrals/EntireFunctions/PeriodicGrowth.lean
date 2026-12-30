import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Filter Complex Set Function Metric
open scoped Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.EntirePeriodicGrowth
open GeneralLinearForms.ArchimedeanWhittakerIntegrals

lemma growth (G : ℂ → ℂ) (C α : ℝ) (hG : Differentiable ℂ G) (h0 : 0 ≤ α) (h1 : α < 1)
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖G z‖ ≤ C * ‖z‖ ^ α) (z w : ℂ) : G z = G w := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 1 (by simp))
    simpa using this
  apply is_const_of_deriv_eq_zero hG
  intro c
  have hlim : Tendsto (fun R : ℝ => C * 2 ^ α * R ^ (-(1 - α))) atTop (𝓝 (C * 2 ^ α * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul _
  rw [mul_zero] at hlim
  have hle : ∀ᶠ R : ℝ in atTop, ‖deriv G c‖ ≤ C * 2 ^ α * R ^ (-(1 - α)) := by
    filter_upwards [eventually_ge_atTop (‖c‖ + 1)] with R hR
    have hc := norm_nonneg c
    have hR0 : 0 < R := by linarith
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := C * (2 * R) ^ α) hR0
      hG.diffContOnCl (fun z hz => by
        have hz' : ‖z - c‖ = R := by simpa [dist_eq_norm] using hz
        have u1 : ‖z‖ ≤ 2 * R := by
          have := norm_add_le (z - c) c
          rw [sub_add_cancel] at this; linarith
        have u2 : 1 ≤ ‖z‖ := by
          have := norm_sub_le z c
          linarith
        exact (hb z u2).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) u1 h0) hC))
    refine h.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) hR0.le, neg_sub, Real.rpow_sub hR0, Real.rpow_one]
    ring
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim hle)

theorem main : St_per := by
  intro p C θ hp hper hθ hb
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  have hpP : Periodic p ((1 : ℝ) : ℂ) := by intro s; simpa using hper s
  set f : ℂ → ℂ := fun s => p s * Periodic.qParam 1 s with hf
  have hqP : ∀ s, Periodic.qParam 1 (s + 1) = Periodic.qParam 1 s := by
    intro s
    simp only [Periodic.qParam, ofReal_one, div_one, mul_add, mul_one, exp_add, exp_two_pi_mul_I]
  have hfP : Periodic f ((1 : ℝ) : ℂ) := by
    intro s; simp only [hf, ofReal_one, hper, hqP]
  have hfd : Differentiable ℂ f := hp.mul Periodic.differentiable_qParam
  have hz : ZeroAtFilter (comap im atTop) f := by
    have hl : Tendsto (fun s : ℂ => C * Real.exp (-((2 * π - θ) * s.im))) (comap im atTop) (𝓝 (C * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact (tendsto_comap (f := im) (x := atTop)).const_mul_atTop (by linarith)
    rw [mul_zero] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (0 : ℝ))] with s hs
    rw [hf, norm_mul, Periodic.norm_qParam]
    have := hb s
    rw [abs_of_nonneg hs] at this
    calc _ ≤ C * Real.exp (θ * s.im) * Real.exp (-2 * π * s.im / 1) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  set H := Periodic.cuspFunction 1 f with hH
  have hH0 : H 0 = 0 := Periodic.cuspFunction_zero_of_zero_at_inf one_pos hz
  have hHd : Differentiable ℂ H := by
    intro q
    by_cases hq : q = 0
    · rw [hq]
      exact Periodic.differentiableAt_cuspFunction_zero one_pos hfP
        (Eventually.of_forall fun z => hfd z) hz.boundedAtFilter
    · rw [← Periodic.qParam_right_inv one_ne_zero hq]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hfP (hfd _)
  set G := dslope H 0 with hGdef
  have hGd : Differentiable ℂ G := by
    rw [← differentiableOn_univ] at hHd ⊢
    exact (Complex.differentiableOn_dslope univ_mem).2 hHd
  have hGp : ∀ s, G (Periodic.qParam 1 s) = p s := by
    intro s
    have hne := Periodic.qParam_ne_zero (h := 1) s
    rw [hGdef, dslope_of_ne _ hne, slope_def_field, hH0, hH,
      Periodic.eq_cuspFunction one_ne_zero hfP, hf]
    field_simp
    simp
  set θ' := max θ 0 with hθ'
  have key : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖G z‖ ≤ C * ‖z‖ ^ (θ' / (2 * π)) := by
    intro z hz1
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz1; linarith
    have hlog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1
    rw [← Periodic.qParam_right_inv (h := 1) one_ne_zero hz0, hGp,
      Periodic.qParam_right_inv (h := 1) one_ne_zero hz0]
    refine (hb _).trans ?_
    rw [Periodic.im_invQParam, Real.rpow_def_of_pos (by linarith)]
    have e : |-1 / (2 * π) * Real.log ‖z‖| = Real.log ‖z‖ / (2 * π) := by
      rw [abs_mul, abs_of_nonneg hlog, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.2
    have : θ * (Real.log ‖z‖ / (2 * π)) ≤ θ' * (Real.log ‖z‖ / (2 * π)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  intro s
  rw [← hGp s, ← hGp 0]
  refine growth G C (θ' / (2 * π)) hGd (by positivity) ?_ key _ _
  rw [div_lt_one (by positivity)]
  exact max_lt hθ (by positivity)

end GeneralLinearForms.Proofs₂.EntirePeriodicGrowth
