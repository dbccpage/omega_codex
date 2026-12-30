import Mathlib
set_option autoImplicit false
open Complex Filter Topology Metric
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem entire_eq (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ u : ℂ, 1 / 2 < u.re → f u = g u) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hev : f =ᶠ[𝓝 (1 : ℂ)] g := by
    have : {u : ℂ | 1 / 2 < u.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    filter_upwards [this] with u hu using h u hu
  funext z
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ z)

theorem region_eq (a : ℝ) (ha : a < 1 / 2) (f g : ℂ → ℂ) (hf : DifferentiableOn ℂ f {u | a < u.re})
    (hg : DifferentiableOn ℂ g {u | a < u.re}) (h : ∀ u : ℂ, 1 / 2 < u.re → f u = g u) :
    Set.EqOn f g {u | a < u.re} := by
  have hU : IsOpen {u : ℂ | a < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfa : AnalyticOnNhd ℂ f {u | a < u.re} := hf.analyticOnNhd hU
  have hga : AnalyticOnNhd ℂ g {u | a < u.re} := hg.analyticOnNhd hU
  have hev : f =ᶠ[𝓝 (1 : ℂ)] g := by
    have : {u : ℂ | 1 / 2 < u.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    filter_upwards [this] with u hu using h u hu
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_halfSpace_re_gt a).isPreconnected
    (by simp; linarith) hev

theorem glue (a : ℝ) (ha : a < 1 / 2) (F : ℂ → ℂ)
    (h : ∀ s₀ : ℂ, a < s₀.re → ∃ I M : ℂ → ℂ, DifferentiableOn ℂ I {u | a < u.re} ∧
      DifferentiableOn ℂ M {u | a < u.re} ∧ M s₀ ≠ 0 ∧ ∀ u : ℂ, 1 / 2 < u.re → I u = M u * F u) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {u | a < u.re} ∧ ∀ u : ℂ, 1 / 2 < u.re → G u = F u := by
  classical
  let G : ℂ → ℂ := fun u =>
    if hu : a < u.re then (h u hu).choose u / (h u hu).choose_spec.choose u else 0
  refine ⟨G, ?_, ?_⟩
  · intro s₀ hs₀
    obtain ⟨I0, M0, hI0, hM0, hM0s, hE0⟩ := h s₀ hs₀
    have hopen : IsOpen {u : ℂ | a < u.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev1 : ∀ᶠ u in 𝓝 s₀, a < u.re := hopen.mem_nhds hs₀
    have hM0a : AnalyticAt ℂ M0 s₀ := hM0.analyticAt (hopen.mem_nhds hs₀)
    have hev2 : ∀ᶠ u in 𝓝 s₀, M0 u ≠ 0 := hM0a.continuousAt.eventually_ne hM0s
    have hAn : AnalyticAt ℂ (fun u => I0 u / M0 u) s₀ := (hI0.analyticAt (hopen.mem_nhds hs₀)).div hM0a hM0s
    refine hAn.congr ?_
    filter_upwards [hev1, hev2] with u hu hMu
    simp only [G, dif_pos hu]
    obtain ⟨hIu, hMu', hMuu, hEu⟩ := (h u hu).choose_spec.choose_spec
    have key := region_eq a ha (fun z => (h u hu).choose z * M0 z) (fun z => I0 z * (h u hu).choose_spec.choose z)
      (hIu.mul hM0) (hI0.mul hMu') (fun z hz => by rw [hEu z hz, hE0 z hz]; ring)
    have hu' : (h u hu).choose u * M0 u = I0 u * (h u hu).choose_spec.choose u := key hu
    rw [div_eq_div_iff hMu hMuu]
    exact hu'.symm
  · intro u hu
    have hau : a < u.re := lt_trans ha hu
    simp only [G, dif_pos hau]
    obtain ⟨_, _, hMuu, hEu⟩ := (h u hau).choose_spec.choose_spec
    rw [hEu u hu, mul_div_cancel_left₀ _ hMuu]

theorem rpow32 (y : ℝ) (hy : 0 ≤ y) : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hy (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

theorem ineq32 (x : ℝ) (hx : 0 ≤ x) : (x + 1) ^ (3 / 2 : ℝ) ≤ 4 * (x ^ (3 / 2 : ℝ) + 1) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ x = s ^ 2 := ⟨Real.sqrt x, Real.sqrt_nonneg x, (Real.sq_sqrt hx).symm⟩
  rw [rpow32 _ (by positivity), rpow32 _ (by positivity), Real.sqrt_sq hs]
  have hs1 : Real.sqrt (s ^ 2 + 1) ≤ s + 1 := by
    have h2 : s ^ 2 + 1 ≤ (s + 1) ^ 2 := by nlinarith
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at this
  calc (s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1) ≤ (s ^ 2 + 1) * (s + 1) :=
        mul_le_mul_of_nonneg_left hs1 (by positivity)
    _ ≤ 4 * (s ^ 2 * s + 1) := by nlinarith [mul_nonneg hs (sq_nonneg (s - 1)), sq_nonneg (s - 2 / 5)]

theorem le_exp_rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.exp (x ^ (3 / 2 : ℝ)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ x = s ^ 2 := ⟨Real.sqrt x, Real.sqrt_nonneg x, (Real.sq_sqrt hx).symm⟩
  rw [rpow32 _ (by positivity), Real.sqrt_sq hs]
  have := Real.add_one_le_exp (s ^ 2 * s)
  nlinarith [mul_nonneg hs (sq_nonneg (s - 1)), sq_nonneg s]

theorem grow (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (G I M A : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G {u | -ϑ < u.re}) (hGF : ∀ u : ℂ, 1 / 2 < u.re → G u = u * A u)
    (hI : DifferentiableOn ℂ I {u | -ϑ < u.re}) (hM : DifferentiableOn ℂ M {u | -ϑ < u.re}) (hIM : ∀ u : ℂ, 1 / 2 < u.re → I u = M u * (u * A u))
    (C : ℝ) (hC : 0 < C) (hIb : ∀ u : ℂ, -(3 * ϑ / 4) ≤ u.re → u.re ≤ 2 → ‖I u‖ ≤ C * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8))
    (hMb : ∀ u : ℂ, -ϑ / 2 ≤ u.re → u.re ≤ 1 → ∃ r : ℝ, 0 < r ∧ r ≤ ϑ / 4 ∧
      ∀ z ∈ Metric.sphere u r, C⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 8) ≤ ‖M z‖)
    (C' : ℝ) (hA : ∀ u : ℂ, 1 ≤ u.re → ‖A u‖ ≤ C') :
    ∃ K : ℝ, ∀ u : ℂ, -ϑ / 2 ≤ u.re → ‖G u‖ ≤ K * Real.exp (‖u‖ ^ (3 / 2 : ℝ)) := by
  set U : Set ℂ := {u | -ϑ < u.re} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hEq : Set.EqOn I (fun z => M z * G z) U := by
    have hfa : AnalyticOnNhd ℂ I U := hI.analyticOnNhd hUo
    have hga : AnalyticOnNhd ℂ (fun z => M z * G z) U := fun z hz => (hM.analyticOnNhd hUo z hz).mul (hG z hz)
    have hU : IsPreconnected U := (convex_halfSpace_re_gt (-ϑ)).isPreconnected
    have h1 : (1 : ℂ) ∈ U := by simp [hUdef]; linarith
    have hev : I =ᶠ[𝓝 (1 : ℂ)] fun z => M z * G z := by
      have : {u : ℂ | 1 / 2 < u.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
      filter_upwards [this] with u hu
      rw [hIM u hu, hGF u hu]
    exact hfa.eqOn_of_preconnected_of_eventuallyEq hga hU h1 hev
  have hC'0 : 0 ≤ C' := le_trans (norm_nonneg _) (hA 1 (by simp))
  refine ⟨max C' (C ^ 2 * Real.exp 1), fun u hu => ?_⟩
  have hE0 : 0 < Real.exp (‖u‖ ^ (3 / 2 : ℝ)) := Real.exp_pos _
  rcases le_or_gt u.re 1 with h1 | h1
  · obtain ⟨r, hr, hrϑ, hrM⟩ := hMb u hu h1
    have hre : ∀ z ∈ Metric.closedBall u r, -ϑ < z.re ∧ -(3 * ϑ / 4) ≤ z.re ∧ z.re ≤ 2 ∧ ‖z‖ ≤ ‖u‖ + 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h3 : |(z - u).re| ≤ ‖z - u‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re, abs_le] at h3
      have h4 : ‖z‖ ≤ ‖u‖ + ‖z - u‖ := by
        calc ‖z‖ = ‖u + (z - u)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hbound : ∀ z ∈ frontier (Metric.ball u r), ‖G z‖ ≤ C ^ 2 * Real.exp (‖u‖ ^ (3 / 2 : ℝ) + 1) := by
      intro z hz
      rw [frontier_ball u hr.ne'] at hz
      obtain ⟨hzU, hz1, hz2, hzn⟩ := hre z (Metric.sphere_subset_closedBall hz)
      set s := ‖z‖ ^ (3 / 2 : ℝ) with hs
      have hMz := hrM z hz
      have hpos : 0 < C⁻¹ * Real.exp (-s / 8) := by positivity
      have hIz := hIb z hz1 hz2
      have heq : ‖I z‖ = ‖G z‖ * ‖M z‖ := by rw [hEq hzU]; simp only [norm_mul]; ring
      have hmain : ‖G z‖ ≤ C ^ 2 * Real.exp (s / 4) := by
        have e : C * Real.exp (s / 8) = (C ^ 2 * Real.exp (s / 4)) * (C⁻¹ * Real.exp (-s / 8)) := by
          calc C * Real.exp (s / 8) = C * 1 * Real.exp (s / 4 + -s / 8) := by ring_nf
            _ = (C ^ 2 * Real.exp (s / 4)) * (C⁻¹ * Real.exp (-s / 8)) := by
              rw [Real.exp_add, ← mul_inv_cancel₀ hC.ne']; ring
        refine le_of_mul_le_mul_right ?_ hpos
        calc ‖G z‖ * (C⁻¹ * Real.exp (-s / 8)) ≤ ‖G z‖ * ‖M z‖ :=
              mul_le_mul_of_nonneg_left hMz (norm_nonneg _)
          _ = ‖I z‖ := heq.symm
          _ ≤ C * Real.exp (s / 8) := hIz
          _ = _ := e
      have hs4 : s / 4 ≤ ‖u‖ ^ (3 / 2 : ℝ) + 1 := by
        have h5 : s ≤ (‖u‖ + 1) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hzn (by norm_num)
        have h6 := ineq32 ‖u‖ (norm_nonneg _)
        linarith
      calc ‖G z‖ ≤ C ^ 2 * Real.exp (s / 4) := hmain
        _ ≤ C ^ 2 * Real.exp (‖u‖ ^ (3 / 2 : ℝ) + 1) := by gcongr
    have hdc : DiffContOnCl ℂ G (Metric.ball u r) := by
      refine DifferentiableOn.diffContOnCl ?_
      intro z hz
      rw [closure_ball u hr.ne'] at hz
      exact (hG z (hre z hz).1).differentiableAt.differentiableWithinAt
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hbound
      (subset_closure (Metric.mem_ball_self hr))
    calc ‖G u‖ ≤ C ^ 2 * Real.exp (‖u‖ ^ (3 / 2 : ℝ) + 1) := hmax
      _ = C ^ 2 * Real.exp 1 * Real.exp (‖u‖ ^ (3 / 2 : ℝ)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · rw [hGF u (by linarith), norm_mul]
    calc ‖u‖ * ‖A u‖ ≤ Real.exp (‖u‖ ^ (3 / 2 : ℝ)) * C' :=
          mul_le_mul (le_exp_rpow_three_halves _ (norm_nonneg _)) (hA u h1.le) (norm_nonneg _) hE0.le
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _

end ArtinGaloisProofs.a12_as
