import Mathlib

open Complex Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.UnfoldedIntegralFactorisation

theorem exists_analytic_continuation_past_one (H H₀ : ℂ → ℂ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (hH₀ : DifferentiableOn ℂ H₀ {s | 0 < s.re})
    (h1 : H₀ 1 ≠ 0) (hx : ∀ x : ℝ, 1 < x → H₀ x ≠ 0) (u σ₀ : ℝ) (Z : ℝ → ℂ)
    (hZ : ∀ x : ℝ, σ₀ < x → H x = Z x * (((x : ℂ) - 1 - u * I) * (H₀ x / ((x : ℂ) - 1)))) :
    ∃ (ε : ℝ) (g : ℂ → ℂ), 0 < ε ∧ ε < 1 ∧ (∀ x : ℝ, 1 - ε < x → AnalyticAt ℂ g x) ∧
      ∀ x : ℝ, max σ₀ 1 < x → Z x = g x := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have aH : ∀ x : ℝ, 0 < x → AnalyticAt ℂ H x := fun x h => hH.analyticAt (hopen.mem_nhds (by simpa using h))
  have aH₀ : ∀ x : ℝ, 0 < x → AnalyticAt ℂ H₀ x := fun x h => hH₀.analyticAt (hopen.mem_nhds (by simpa using h))
  have hc : ContinuousAt H₀ 1 := by
    have := (aH₀ 1 one_pos).continuousAt
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_ne h1)
  have hε0 : 0 < min δ 1 / 2 := by positivity
  have hε1 : min δ 1 / 2 < 1 := by have := min_le_right δ 1; linarith
  have hεδ : min δ 1 / 2 < δ := by have := min_le_left δ 1; linarith
  have hne : ∀ x : ℝ, 1 - min δ 1 / 2 < x → H₀ x ≠ 0 := by
    intro x h
    rcases lt_or_ge 1 x with h2 | h2
    · exact hx x h2
    · apply hball
      rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      constructor <;> linarith
  have hpos : ∀ x : ℝ, 1 - min δ 1 / 2 < x → 0 < x := fun x h => by linarith
  by_cases hu : u = 0
  · refine ⟨min δ 1 / 2, fun s => H s / H₀ s, hε0, hε1, fun x h => (aH x (hpos x h)).div (aH₀ x (hpos x h)) (hne x h),
      fun x h => ?_⟩
    have h3 : σ₀ < x := lt_of_le_of_lt (le_max_left _ _) h
    have h4 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_right _ _) h
    have h5 : (x : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (by linarith)
    have h6 := hZ x h3
    have h7 := hx x h4
    rw [hu] at h6
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h6
    show Z x = H x / H₀ x
    rw [h6]; field_simp
  · have hd : ∀ x : ℝ, (x : ℂ) - 1 - u * I ≠ 0 := by
      intro x h
      have := congrArg Complex.im h
      simp at this
      exact hu this
    refine ⟨min δ 1 / 2, fun s => H s * (s - 1) / ((s - 1 - u * I) * H₀ s), hε0, hε1, fun x h => ?_, fun x h => ?_⟩
    · refine ((aH x (hpos x h)).mul (analyticAt_id.sub analyticAt_const)).div
        (((analyticAt_id.sub analyticAt_const).sub analyticAt_const).mul (aH₀ x (hpos x h))) ?_
      exact mul_ne_zero (hd x) (hne x h)
    · have h3 : σ₀ < x := lt_of_le_of_lt (le_max_left _ _) h
      have h4 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_right _ _) h
      have h5 : (x : ℂ) - 1 ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (by linarith)
      have h6 := hZ x h3
      have h7 := hx x h4
      have h8 := hd x
      show Z x = H x * ((x : ℂ) - 1) / (((x : ℂ) - 1 - u * I) * H₀ x)
      rw [h6]; field_simp

end GeneralLinearForms.Proofs₂.UnfoldedIntegralFactorisation
