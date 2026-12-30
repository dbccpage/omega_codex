import Gln.ForMathlib.Complements
import Gln.ForMathlib.LogDerivLemmas
import Gln.ForMathlib.Calculus.HolomorphicLog

open Complex Metric Set Filter Topology

namespace Science.ZerosInDisc

private theorem exists_factor_point {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {a : ℂ}
    (ha : a ∈ U) (h : analyticOrderAt f a ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g a ≠ 0 ∧
      ∀ z, f z = (z - a) ^ analyticOrderNatAt f a * g z := by
  classical
  obtain ⟨g₀, h1, h2, h3⟩ := (hf a ha).analyticOrderAt_ne_top.1 h
  set n := analyticOrderNatAt f a
  refine ⟨fun z => if z = a then g₀ a else f z / (z - a) ^ n, ?_, by simpa using h2, ?_⟩
  · intro z hz
    by_cases hza : z = a
    · subst hza
      refine h1.congr ?_
      filter_upwards [h3] with w hw
      by_cases hw' : w = z
      · simp [hw']
      · have : (w - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hw')
        simp only [hw', ite_false, hw, smul_eq_mul]
        field_simp
    · have : AnalyticAt ℂ (fun w => f w / (w - a) ^ n) z :=
        (hf z hz).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hza))
      refine this.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hza] with w hw
      simp [hw]
  · intro z
    by_cases hza : z = a
    · subst hza
      simpa using h3.self_of_nhds
    · have : (z - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hza)
      simp only [hza, ite_false]
      field_simp

theorem exists_factor {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ U) (h : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert a Z haZ ih =>
    obtain ⟨g, hg, hg0, hfg⟩ := ih (fun ρ hρ => hZ ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => h ρ (Finset.mem_insert_of_mem hρ))
    have haU := hZ a (Finset.mem_insert_self _ _)
    have hP : AnalyticAt ℂ (fun z : ℂ => ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) a :=
      Finset.analyticAt_fun_prod _ fun ρ _ => by fun_prop
    have hP0 : (∏ ρ ∈ Z, (a - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ρ hρ =>
        pow_ne_zero _ (sub_ne_zero.2 (by rintro rfl; exact haZ hρ))
    have hord : analyticOrderAt f a = analyticOrderAt g a := by
      have e : f = (fun z : ℂ => ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g := funext hfg
      have := analyticOrderAt_mul hP (hg a haU)
      rw [← e, hP.analyticOrderAt_eq_zero.2 hP0, zero_add] at this
      exact this
    obtain ⟨k, hk, hk0, hgk⟩ := exists_factor_point hg haU
      (hord ▸ h a (Finset.mem_insert_self _ _))
    have hn : analyticOrderNatAt g a = analyticOrderNatAt f a := by
      simp [analyticOrderNatAt, hord]
    refine ⟨k, hk, ?_, ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.1 hρ with rfl | hρ
      · exact hk0
      · intro h0
        exact hg0 ρ hρ (by rw [hgk, h0, mul_zero])
    · intro z
      rw [Finset.prod_insert haZ, hfg z, hgk z, hn]
      ring

theorem logDeriv_factor {f g : ℂ → ℂ} (Z : Finset ℂ) (m : ℂ → ℕ)
    (hfg : ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * g z) {s : ℂ} (hg : DifferentiableAt ℂ g s)
    (hs : f s ≠ 0) : logDeriv f s = ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) + logDeriv g s := by
  have e : f = fun z => (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * g z := funext hfg
  rw [hfg] at hs
  have h1 := left_ne_zero_of_mul hs
  rw [e, logDeriv_fun_mul s h1 (right_ne_zero_of_mul hs) (by fun_prop) hg,
    logDeriv_fun_prod (Finset.prod_ne_zero_iff.1 h1) (fun _ _ => by fun_prop)]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [logDeriv_fun_pow (f := fun z => z - ρ) (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

theorem norm_logDeriv_le_of_ne_zero {g : ℂ → ℂ} {c s : ℂ} {r r₁ K : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r) (hK : 0 < K) (hg : AnalyticOnNhd ℂ g (ball c r))
    (h0 : ∀ z ∈ ball c r, g z ≠ 0) (hb : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp K * ‖g c‖)
    (hs : s ∈ closedBall c r₁) : ‖logDeriv g s‖ ≤ 8 * K * r / (r - r₁) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hc0 := h0 c (mem_ball_self hr0)
  obtain ⟨h, hd, hc, he⟩ := MeanField.exists_log_on_ball (Ξ := fun z => g z / g c) (w := 0) hr0
    (hg.differentiableOn.div_const _) (fun z hz => div_ne_zero (h0 z hz) hc0) (by simp [hc0])
  have hexp : ∀ z ∈ ball c r, g z = g c * exp (h z) := fun z hz => by rw [he z hz, mul_div_cancel₀ _ hc0]
  have hh : ∀ z ∈ ball c r, HasDerivAt h (logDeriv g z) z := fun z hz => by
    have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := (h1.cexp.const_mul (g c)).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hz) hexp)
    rwa [logDeriv_apply, h2.deriv, ← mul_assoc, ← hexp z hz, mul_div_cancel_left₀ _ (h0 z hz)]
  have hgc : 0 < ‖g c‖ := norm_pos_iff.2 (h0 c (mem_ball_self hr0))
  have hre : ∀ z ∈ ball c r, (h z).re ≤ K := by
    intro z hz
    have := hb z hz
    rw [hexp z hz, norm_mul, norm_exp, mul_comm] at this
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_right this hgc)
  have hsh : ∀ w ∈ ball (0 : ℂ) r, c + w ∈ ball c r := by
    intro w hw
    simpa [dist_eq_norm] using hw
  have hBC : ∀ z ∈ ball c r, ‖h z‖ ≤ 2 * K * ‖z - c‖ / (r - ‖z - c‖) := by
    intro z hz
    have := borelCaratheodory_zero (f := fun w => h (c + w)) (z := z - c) hK
      (fun w hw => ((hh _ (hsh w hw)).differentiableAt.comp w (by fun_prop)).differentiableWithinAt)
      (fun w hw => hre _ (hsh w hw)) hr0 (by simpa [dist_eq_norm] using hz) (by simpa using hc)
    simpa using this
  set δ := (r - r₁) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hsc : ‖s - c‖ ≤ r₁ := by simpa [dist_eq_norm] using hs
  have hsub : ∀ z ∈ closedBall s δ, ‖z - c‖ ≤ r - δ := by
    intro z hz
    have h1 : ‖z - s‖ ≤ δ := by simpa [dist_eq_norm] using hz
    have := norm_sub_le_norm_sub_add_norm_sub z s c
    linarith
  have hsub' : closedBall s δ ⊆ ball c r := fun z hz => by
    have := hsub z hz
    rw [mem_ball, dist_eq_norm]; linarith
  have hd : DiffContOnCl ℂ h (ball s δ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball s hδ0.ne']
    exact fun z hz => (hh z (hsub' hz)).differentiableAt.differentiableWithinAt
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 2 * K * r / δ) hδ0 hd (by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    have h1 := hsub z hz'
    refine (hBC z (hsub' hz')).trans ?_
    gcongr <;> linarith)
  rw [(hh s (hsub' (mem_closedBall_self hδ0.le))).deriv] at this
  refine this.trans (le_of_eq ?_)
  have : r - r₁ ≠ 0 := by linarith
  rw [hδ]; field_simp; ring

end Science.ZerosInDisc
