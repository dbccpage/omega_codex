import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EntireFunctionLemmas

open Complex Polynomial Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityPolynomialGrowth
open GeneralLinearForms.GammaMultiplicativity

theorem main : EntirePolynomialGrowthIsPolynomial := by
  intro f b
  induction b generalizing f with
  | zero =>
    intro C hf hb
    refine ⟨Polynomial.C (f 0), fun x => ?_⟩
    rw [eval_C]
    refine hf.apply_eq_apply_of_bounded ?_ x 0
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa using hb x
  | succ b ih =>
    intro C hf hb
    have hg : Differentiable ℂ (dslope f 0) := by
      have := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) (f := f) Filter.univ_mem).2 hf.differentiableOn
      exact differentiableOn_univ.1 this
    have hC : 0 ≤ C := by
      have := hb 0
      simp at this
      exact (norm_nonneg _).trans this
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuous.continuousOn
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
    obtain ⟨P, hP⟩ := ih (dslope f 0) (4 * C + K) hg (fun x => by
      have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ b := one_le_pow₀ (by linarith [norm_nonneg x])
      by_cases hx : ‖x‖ ≤ 1
      · have := hK x (by simpa using hx)
        nlinarith
      · push Not at hx
        have hx0 : x ≠ 0 := by
          intro h; rw [h, norm_zero] at hx; linarith
        rw [dslope_of_ne _ hx0, slope_def_field, norm_div, sub_zero, div_le_iff₀ (by linarith)]
        have e1 : ‖f x - f 0‖ ≤ C * (1 + ‖x‖) ^ (b + 1) + C := by
          have h0 := hb 0
          simp at h0
          exact (norm_sub_le _ _).trans (add_le_add (hb x) h0)
        have e2 : C * (1 + ‖x‖) ^ (b + 1) ≤ 2 * C * (1 + ‖x‖) ^ b * ‖x‖ := by
          rw [pow_succ]
          have : 0 ≤ C * (1 + ‖x‖) ^ b := by positivity
          nlinarith
        have e3 : C ≤ 2 * C * (1 + ‖x‖) ^ b * ‖x‖ := by
          have : C * 1 ≤ C * (1 + ‖x‖) ^ b := mul_le_mul_of_nonneg_left h1 hC
          have h3 : 0 ≤ C * (1 + ‖x‖) ^ b := by positivity
          nlinarith
        have e4 : 0 ≤ K * (1 + ‖x‖) ^ b * ‖x‖ := by positivity
        nlinarith)
    refine ⟨Polynomial.C (f 0) + X * P, fun x => ?_⟩
    have := sub_smul_dslope f 0 x
    rw [sub_zero, smul_eq_mul, hP] at this
    simp only [eval_add, eval_C, eval_mul, eval_X]
    rw [this]; ring

end GeneralLinearForms.Proofs₂.RationalityPolynomialGrowth
