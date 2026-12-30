import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.QuotientRationality

open Complex Metric Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ImaginaryPeriodIdentity
open GeneralLinearForms.GammaMultiplicativity

theorem cpow_add_period {q : ℝ} (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ (s + pd q) = (q : ℂ) ^ s := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hl : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  rw [cpow_add _ _ h0]
  have : (q : ℂ) ^ pd q = 1 := by
    rw [cpow_def_of_ne_zero h0, ← ofReal_log (by linarith), pd, mul_div_cancel₀ _ hl, exp_two_pi_mul_I]
  rw [this, mul_one]

theorem main : EntireQuotientPeriodic := by
  rintro q A B ⟨hq, hA, hB, -, -, f, f', K, K', r, hr, -, -, h1, -⟩
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hL : AnalyticOnNhd ℂ (fun s => A (s + pd q) * B s) Set.univ :=
    ((hA.comp (differentiable_id.add_const _)).mul hB).differentiableOn.analyticOnNhd isOpen_univ
  have hR : AnalyticOnNhd ℂ (fun s => A s * B (s + pd q)) Set.univ :=
    (hA.mul (hB.comp (differentiable_id.add_const _))).differentiableOn.analyticOnNhd isOpen_univ
  set s0 : ℂ := ((Real.logb q (r / 2) : ℝ) : ℂ) with hs0
  have hc : Continuous fun s : ℂ => ‖(q : ℂ) ^ s‖ := by
    haveI : NeZero (q : ℂ) := ⟨h0⟩
    exact (continuous_const_cpow (z := (q : ℂ))).norm
  have hs : ‖(q : ℂ) ^ s0‖ < r := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith), hs0, ofReal_re, Real.rpow_logb (by linarith) hq.ne' (by linarith)]
    linarith
  have hev : (fun s => A (s + pd q) * B s) =ᶠ[𝓝 s0] fun s => A s * B (s + pd q) := by
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hs] with s hs
    have hs : ‖(q : ℂ) ^ s‖ < r := hs
    have e1 := h1 s hs
    have e2 := h1 (s + pd q) (by rwa [cpow_add_period hq])
    rw [cpow_add_period hq] at e2
    have hY : ((q : ℂ) ^ s) ^ K ≠ 0 := pow_ne_zero _ (by rw [cpow_def_of_ne_zero h0]; exact exp_ne_zero _)
    apply mul_left_cancel₀ hY
    linear_combination B (s + pd q) * e1 - B s * e2
  intro s
  exact congrFun (hL.eq_of_eventuallyEq hR hev) s

end GeneralLinearForms.Proofs₂.ImaginaryPeriodIdentity
