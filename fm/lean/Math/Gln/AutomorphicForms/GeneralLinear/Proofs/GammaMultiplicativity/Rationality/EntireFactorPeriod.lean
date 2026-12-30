import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.QuotientRationality

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityEntireFactor

theorem ev_ne (B : ℂ → ℂ) (hB : Differentiable ℂ B) (h0 : B ≠ 0) (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, B z ≠ 0 := by
  rcases (hB.analyticAt s).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso; apply h0
    have hA : AnalyticOnNhd ℂ B Set.univ := fun z _ => hB.analyticAt z
    have hZ : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun z _ => analyticAt_const
    exact hA.eq_of_eventuallyEq hZ h
  · exact h

theorem cancel (B : ℂ → ℂ) (hB : Differentiable ℂ B) (h0 : B ≠ 0) (u : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hu : ContinuousOn u U) (h : ∀ s ∈ U, u s * B s = 0) : ∀ s ∈ U, u s = 0 := by
  intro s hs
  have h1 : ∀ᶠ z in 𝓝[≠] s, u z = 0 := by
    filter_upwards [ev_ne B hB h0 s, nhdsWithin_le_nhds (hU.mem_nhds hs)] with z hz hzU
    exact (mul_eq_zero.1 (h z hzU)).resolve_right hz
  have h2 : Tendsto u (𝓝[≠] s) (𝓝 (u s)) := ((hu.continuousAt (hU.mem_nhds hs)).tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (h2.congr' h1) tendsto_const_nhds

theorem q0 {q : ℝ} (hq : 1 < q) : (q : ℂ) ≠ 0 := by
  have : q ≠ 0 := by linarith
  exact_mod_cast this

theorem cpow_eq_exp_log_mul {q : ℝ} (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ s = exp ((Real.log q : ℂ) * s) := by
  rw [cpow_def_of_ne_zero (q0 hq), ofReal_log (by linarith)]

theorem xne {q : ℝ} (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ s ≠ 0 := by rw [cpow_eq_exp_log_mul hq]; exact exp_ne_zero _

theorem continuous_const_cpow₂ {q : ℝ} (hq : 1 < q) : Continuous fun s : ℂ => (q : ℂ) ^ s :=
  continuous_id.const_cpow (Or.inl (q0 hq))

theorem surj {q : ℝ} (hq : 1 < q) (x : ℂ) (hx : x ≠ 0) : ∃ s : ℂ, (q : ℂ) ^ (-s) = x ∧ (q : ℂ) ^ s = x⁻¹ := by
  have hL : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  have h : (q : ℂ) ^ (-(-log x / (Real.log q : ℂ))) = x := by
    rw [cpow_eq_exp_log_mul hq]
    have : (Real.log q : ℂ) * -(-log x / (Real.log q : ℂ)) = log x := by field_simp
    rw [this, exp_log hx]
  refine ⟨_, h, ?_⟩
  rw [cpow_neg] at h
  exact inv_eq_iff_eq_inv.1 h

theorem cpow_neg_add_period {q : ℝ} (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ (-(s + GeneralLinearForms.GammaMultiplicativity.pd q)) = (q : ℂ) ^ (-s) := by
  have hL : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  rw [cpow_eq_exp_log_mul hq, cpow_eq_exp_log_mul hq, GeneralLinearForms.GammaMultiplicativity.pd]
  have : (Real.log q : ℂ) * -(s + 2 * Real.pi * I / (Real.log q : ℂ)) = (Real.log q : ℂ) * -s - 2 * Real.pi * I := by
    field_simp; ring
  rw [this, exp_sub, exp_two_pi_mul_I, div_one]

theorem periodic_of_quotient_periodic (q : ℝ) (A B E : ℂ → ℂ) (Q : ℂ[X]) (hq : 1 < q) (hB : Differentiable ℂ B) (h0 : B ≠ 0) (hE : Differentiable ℂ E)
    (hp : ∀ s, A (s + GeneralLinearForms.GammaMultiplicativity.pd q) * B s = A s * B (s + GeneralLinearForms.GammaMultiplicativity.pd q))
    (h : ∀ s, Q.eval ((q : ℂ) ^ (-s)) * A s = E s * B s) (s : ℂ) : E (s + GeneralLinearForms.GammaMultiplicativity.pd q) = E s := by
  set p := GeneralLinearForms.GammaMultiplicativity.pd q
  have hB' : Differentiable ℂ fun s => B (s + p) := hB.comp (differentiable_id.add_const p)
  have hE' : Differentiable ℂ fun s => E (s + p) := hE.comp (differentiable_id.add_const p)
  have h0' : (fun s => B (s + p)) ≠ 0 := fun e => h0 (by
    funext z; have := congrFun e (z - p); simpa using this)
  have k1 : ∀ s ∈ Set.univ, ((E (s + p) - E s) * B (s + p)) * B s = 0 := by
    intro s _
    have a1 := h s
    have a2 := h (s + p)
    rw [cpow_neg_add_period hq] at a2
    have a3 := hp s
    linear_combination (-B s) * a2 + B (s + p) * a1 + (Q.eval ((q : ℂ) ^ (-s))) * a3
  have k2 := cancel B hB h0 _ Set.univ isOpen_univ ((hE'.sub hE).mul hB').continuous.continuousOn k1
  have k3 := cancel _ hB' h0' _ Set.univ isOpen_univ (hE'.sub hE).continuous.continuousOn k2
  exact sub_eq_zero.1 (k3 s trivial)

end GeneralLinearForms.Proofs₂.RationalityEntireFactor
