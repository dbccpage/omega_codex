import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open Complex Filter Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteOrderEntire
open GeneralLinearForms.ConverseTheoremPreliminaries

lemma aux (K m x : ℝ) (hK : 0 ≤ K) (hm : 0 ≤ m) (hx : 0 < x) : K * x ^ m ≤ x ^ (m + 1) + K * K ^ m := by
  have h1 : 0 ≤ x ^ m := Real.rpow_nonneg hx.le m
  have h2 : 0 ≤ K ^ m := Real.rpow_nonneg hK m
  rcases le_total K x with h | h
  · have : x ^ (m + 1) = x ^ m * x := by rw [Real.rpow_add hx, Real.rpow_one]
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h h1, mul_nonneg hK h2]
  · have h3 : x ^ m ≤ K ^ m := Real.rpow_le_rpow hx.le h hm
    have h4 : 0 ≤ x ^ (m + 1) := Real.rpow_nonneg hx.le _
    nlinarith [mul_le_mul_of_nonneg_left h3 hK]

lemma finiteOrder_mul (E E' : ℂ → ℂ) (h : IsEntireFiniteOrderInStrips E) (h' : IsEntireFiniteOrderInStrips E') : IsEntireFiniteOrderInStrips (E * E') := by
  refine ⟨h.1.mul h'.1, fun A => ?_⟩
  obtain ⟨C, ρ, hC⟩ := h.2 A
  obtain ⟨C', ρ', hC'⟩ := h'.2 A
  set m : ℝ := max (max ρ ρ') 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  refine ⟨|C| * |C'| * Real.exp (2 * 2 ^ m), m + 1, fun s hs => ?_⟩
  set x : ℝ := 1 + ‖s‖ with hx
  have hx1 : 1 ≤ x := by have := norm_nonneg s; linarith
  have e1 : x ^ ρ ≤ x ^ m := Real.rpow_le_rpow_of_exponent_le hx1 ((le_max_left _ _).trans (le_max_left _ _))
  have e2 : x ^ ρ' ≤ x ^ m := Real.rpow_le_rpow_of_exponent_le hx1 ((le_max_right _ _).trans (le_max_left _ _))
  have e3 := aux 2 m x (by norm_num) hm0 (by linarith)
  have b1 : ‖E s‖ ≤ |C| * Real.exp (x ^ ρ) :=
    (hC s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have b2 : ‖E' s‖ ≤ |C'| * Real.exp (x ^ ρ') :=
    (hC' s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le)
  calc ‖(E * E') s‖ = ‖E s‖ * ‖E' s‖ := by simp
    _ ≤ (|C| * Real.exp (x ^ ρ)) * (|C'| * Real.exp (x ^ ρ')) :=
        mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
    _ = |C| * |C'| * Real.exp (x ^ ρ + x ^ ρ') := by rw [Real.exp_add]; ring
    _ ≤ |C| * |C'| * Real.exp (2 * 2 ^ m + x ^ (m + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr; linarith
    _ = |C| * |C'| * Real.exp (2 * 2 ^ m) * Real.exp (x ^ (m + 1)) := by rw [Real.exp_add]; ring

lemma finiteOrder_comp_add_const (E : ℂ → ℂ) (c : ℂ) (h : IsEntireFiniteOrderInStrips E) : IsEntireFiniteOrderInStrips fun s => E (s + c) := by
  refine ⟨h.1.comp (differentiable_id.add_const c), fun A => ?_⟩
  obtain ⟨C, ρ, hC⟩ := h.2 (A + |c.re|)
  set m : ℝ := max ρ 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  set K : ℝ := (1 + ‖c‖) ^ m with hK
  have hc1 : 1 ≤ 1 + ‖c‖ := by have := norm_nonneg c; linarith
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by linarith) _
  refine ⟨|C| * Real.exp (K * K ^ m), m + 1, fun s hs => ?_⟩
  set x : ℝ := 1 + ‖s‖ with hx
  have hx1 : 1 ≤ x := by have := norm_nonneg s; linarith
  have hre : |(s + c).re| ≤ A + |c.re| := by
    rw [add_re]; exact (abs_add_le _ _).trans (by linarith)
  have hy1 : 1 ≤ 1 + ‖s + c‖ := by have := norm_nonneg (s + c); linarith
  have hy : 1 + ‖s + c‖ ≤ (1 + ‖c‖) * x := by
    have := norm_add_le s c
    nlinarith [norm_nonneg s, norm_nonneg c, mul_nonneg (norm_nonneg c) (norm_nonneg s)]
  have e1 : (1 + ‖s + c‖) ^ ρ ≤ K * x ^ m :=
    calc (1 + ‖s + c‖) ^ ρ ≤ (1 + ‖s + c‖) ^ m := Real.rpow_le_rpow_of_exponent_le hy1 (le_max_left _ _)
      _ ≤ ((1 + ‖c‖) * x) ^ m := Real.rpow_le_rpow (by linarith) hy hm0
      _ = K * x ^ m := Real.mul_rpow (by linarith) (by linarith)
  have e3 := aux K m x hK0 hm0 (by linarith)
  calc ‖E (s + c)‖ ≤ C * Real.exp ((1 + ‖s + c‖) ^ ρ) := hC _ hre
    _ ≤ |C| * Real.exp ((1 + ‖s + c‖) ^ ρ) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (K * K ^ m + x ^ (m + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr; linarith
    _ = |C| * Real.exp (K * K ^ m) * Real.exp (x ^ (m + 1)) := by rw [Real.exp_add]; ring

lemma finiteOrder_const (c : ℂ) : IsEntireFiniteOrderInStrips fun _ => c := by
  refine ⟨differentiable_const c, fun A => ⟨‖c‖, 0, fun s _ => ?_⟩⟩
  have : (1 : ℝ) ≤ Real.exp ((1 + ‖s‖) ^ (0 : ℝ)) := Real.one_le_exp (by simp)
  nlinarith [norm_nonneg c]

lemma cancel (f g h : ℂ → ℂ) (σ : ℝ) (hh : Differentiable ℂ h) (h0 : h ≠ 0)
    (hf : ContinuousOn f {s | σ < s.re}) (hg : ContinuousOn g {s | σ < s.re})
    (he : ∀ s : ℂ, σ < s.re → f s * h s = g s * h s) (s : ℂ) (hs : σ < s.re) : f s = g s := by
  have ho : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
  have han : AnalyticOnNhd ℂ h Set.univ := fun z _ => hh.analyticAt z
  have hne : ∀ᶠ z in 𝓝[≠] s, h z ≠ 0 := by
    rcases (hh.analyticAt s).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · exact absurd (han.eq_of_eventuallyEq (g := 0) (fun z _ => analyticAt_const) h1) h0
    · exact h1
  have hU : ∀ᶠ z in 𝓝[≠] s, σ < z.re := nhdsWithin_le_nhds (ho.mem_nhds hs)
  have hfg : f =ᶠ[𝓝[≠] s] g := by
    filter_upwards [hne, hU] with z hz hz'
    exact mul_right_cancel₀ hz (he z hz')
  have t1 : Tendsto f (𝓝[≠] s) (𝓝 (f s)) := ((hf.continuousAt (ho.mem_nhds hs)).tendsto).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto g (𝓝[≠] s) (𝓝 (g s)) := ((hg.continuousAt (ho.mem_nhds hs)).tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (t1.congr' hfg) t2

end GeneralLinearForms.Proofs₂.FiniteOrderEntire
