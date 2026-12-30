import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.QuotientRationality

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityOrders

lemma ord_le {u w A B : ℂ → ℂ} {s : ℂ} (hu : AnalyticAt ℂ u s) (hw : AnalyticAt ℂ w s) (hA : AnalyticAt ℂ A s)
    (hB : AnalyticAt ℂ B s) (hws : w s ≠ 0) (h : ∀ᶠ t in 𝓝 s, u t * B t = w t * A t) :
    analyticOrderAt B s ≤ analyticOrderAt A s := by
  have h1 := analyticOrderAt_congr (f := u * B) (g := w * A) h
  rw [analyticOrderAt_mul hu hB, analyticOrderAt_mul hw hA, hw.analyticOrderAt_eq_zero.2 hws, zero_add] at h1
  rw [← h1]
  exact le_add_self

lemma differentiable_ofReal_cpow₂ {q : ℝ} (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ s) := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by linarith
    exact_mod_cast this
  intro s
  exact differentiableAt_id.const_cpow (Or.inl hq0)

lemma dX {q : ℝ} (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) :=
  (differentiable_ofReal_cpow₂ hq).comp differentiable_neg

lemma ne0 {q : ℝ} (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ s ≠ 0 := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by linarith
    exact_mod_cast this
  rw [cpow_def_of_ne_zero hq0]; exact exp_ne_zero _

lemma analyticAt_comp_of_norm_lt {g Z : ℂ → ℂ} {r : ℝ} (hg : DifferentiableOn ℂ g (ball 0 r)) (hZ : Differentiable ℂ Z) {s : ℂ}
    (hs : ‖Z s‖ < r) : AnalyticAt ℂ (fun t => g (Z t)) s := by
  have h1 : AnalyticAt ℂ g (Z s) := hg.analyticAt (isOpen_ball.mem_nhds (by simpa using hs))
  exact h1.comp (hZ.analyticAt s)

lemma cpow_neg_add_int_mul_period {q : ℝ} (hq : 1 < q) (s : ℂ) (k : ℤ) : (q : ℂ) ^ (-(s + k * GeneralLinearForms.GammaMultiplicativity.pd q)) = (q : ℂ) ^ (-s) := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by linarith
    exact_mod_cast this
  have hL0 : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hL : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL0
  rw [cpow_def_of_ne_zero hq0, cpow_def_of_ne_zero hq0, ← ofReal_log (by linarith), exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  unfold GeneralLinearForms.GammaMultiplicativity.pd
  push_cast
  field_simp
  ring

lemma period_eq_two_pi_div_log_mul_I (q : ℝ) : GeneralLinearForms.GammaMultiplicativity.pd q = ((2 * Real.pi / Real.log q : ℝ) : ℂ) * I := by
  unfold GeneralLinearForms.GammaMultiplicativity.pd; push_cast; ring

lemma nz' {q : ℝ} (hq : 1 < q) {B g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (A : ℂ → ℂ) (K : ℕ) (hg : DifferentiableOn ℂ g (ball 0 r))
    (h : ∀ s : ℂ, ‖(q : ℂ) ^ (-s)‖ < r → g ((q : ℂ) ^ (-s)) * A s = ((q : ℂ) ^ (-s)) ^ K * B s) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < r' → g x ≠ 0 := by
  have hq0 : 0 < q := by linarith
  have hga : AnalyticAt ℂ g 0 := hg.analyticAt (ball_mem_nhds 0 hr)
  rcases hga.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.mp h0
    set d := min e r with hd
    have hdpos : 0 < d := lt_min he hr
    set s0 : ℂ := ((-Real.logb q (d / 2) : ℝ) : ℂ) with hs0
    have hn : ‖(q : ℂ) ^ (-s0)‖ < d := by
      rw [norm_cpow_eq_rpow_re_of_pos hq0, hs0]
      simp only [neg_re, ofReal_re, neg_neg]
      rw [Real.rpow_logb hq0 hq.ne' (by linarith)]
      linarith
    have hev : ∀ᶠ s in 𝓝 s0, ‖(q : ℂ) ^ (-s)‖ < d :=
      ((dX hq).continuous.norm.continuousAt).eventually_lt continuousAt_const hn
    apply hB0
    apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := s0) (fun s _ => hB.analyticAt s) (fun s _ => analyticAt_const (v := (0:ℂ)))
    filter_upwards [hev] with s hs
    have h1 := h s (hs.trans_le (min_le_right _ _))
    rw [hball _ (by simpa using hs.trans_le (min_le_left _ _)), zero_mul] at h1
    have := mul_eq_zero.mp h1.symm
    rcases this with h2 | h2
    · exact absurd h2 (pow_ne_zero _ (ne0 hq _))
    · simpa using h2
  · rw [eventually_nhdsWithin_iff] at h0
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.mp h0
    refine ⟨min e r, lt_min he hr, min_le_right _ _, fun x hx hxn => ?_⟩
    exact hball x (by simpa using hxn.trans_le (min_le_left _ _)) hx

end GeneralLinearForms.Proofs₂.RationalityOrders
