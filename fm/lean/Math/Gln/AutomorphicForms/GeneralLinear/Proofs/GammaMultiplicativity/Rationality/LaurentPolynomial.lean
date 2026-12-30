import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EntireFunctionLemmas

open Complex Polynomial Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.LaurentExpansion

theorem main : GeneralLinearForms.GammaMultiplicativity.EntirePolynomialGrowthIsPolynomial → GeneralLinearForms.GammaMultiplicativity.PolynomialGrowthLaurentPolynomial := by
  intro hpg f a b C r hf hr h0 hinf
  set g : ℂ → ℂ := fun x => if x = 0 then 0 else x ^ (a + 1) * f x with hg
  have g0 : g 0 = 0 := by simp [hg]
  have gne : ∀ x, x ≠ 0 → g x = x ^ (a + 1) * f x := fun x hx => by simp [hg, hx]
  have hd1 : DifferentiableOn ℂ g (Set.univ \ {0}) := by
    have h1 : DifferentiableOn ℂ (fun x => x ^ (a + 1) * f x) (Set.univ \ {0}) := by
      apply DifferentiableOn.mul
      · exact (differentiable_id.pow _).differentiableOn
      · exact hf.mono (fun x hx => hx.2)
    exact h1.congr (fun x hx => gne x hx.2)
  have hc : ContinuousAt g 0 := by
    rw [ContinuousAt, g0]
    have hlim : Tendsto (fun x : ℂ => C * ‖x‖) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun x : ℂ => C * ‖x‖) (𝓝 0) (𝓝 (C * ‖(0:ℂ)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      simpa using this
    apply squeeze_zero_norm' _ hlim
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with x hx
    have hx' : ‖x‖ < r := by simpa using hx
    by_cases hx0 : x = 0
    · simp [hx0, g0]
    · rw [gne x hx0, norm_mul, norm_pow, pow_succ]
      have := mul_le_mul_of_nonneg_right (h0 x hx0 hx') (norm_nonneg x)
      nlinarith [this]
  have hd : Differentiable ℂ g := by
    have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (f := g) (s := Set.univ) (c := 0) Filter.univ_mem).1 ⟨hd1, hc⟩
    exact differentiableOn_univ.1 this
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) r⁻¹).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hM0 : 0 ≤ M := by
    have := hM 0 (by simp [hr.le])
    simpa [g0] using this
  obtain ⟨P, hP⟩ := hpg g (a + 1 + b) (|C| + M) hd (by
    intro x
    have h1 : (1:ℝ) ≤ (1 + ‖x‖) ^ (a + 1 + b) := one_le_pow₀ (by linarith [norm_nonneg x])
    by_cases hx : ‖x‖ ≤ r⁻¹
    · have := hM x (by simpa using hx)
      nlinarith [abs_nonneg C]
    · push Not at hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
        linarith [hx, hr]
      rw [gne x hx0, norm_mul, norm_pow]
      have h2 : ‖x‖ ^ (a + 1) * ‖f x‖ ≤ ‖x‖ ^ (a + 1) * (|C| * ‖x‖ ^ b) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hinf x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have h3 : ‖x‖ ^ (a + 1 + b) ≤ (1 + ‖x‖) ^ (a + 1 + b) :=
        pow_le_pow_left₀ (norm_nonneg x) (by linarith) _
      have h4 : ‖x‖ ^ (a + 1) * (|C| * ‖x‖ ^ b) = |C| * ‖x‖ ^ (a + 1 + b) := by
        rw [pow_add _ (a + 1) b]; ring
      have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
      have h6 : 0 ≤ M * (1 + ‖x‖) ^ (a + 1 + b) := by positivity
      linarith)
  exact ⟨P, a + 1, fun x hx => by rw [← hP x, gne x hx]⟩

end GeneralLinearForms.Proofs₂.LaurentExpansion
