import Gln.ForMathlib.Complements

open Complex MeasureTheory Set

namespace Science.Perron

lemma norm_inv_mul_add_one_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖1 / ((σ + t * I) * (σ + t * I + 1))‖ ≤ 4 * (1 + t ^ 2)⁻¹ := by
  have h1 : ‖(σ + t * I : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have h2 : ‖(σ + t * I + 1 : ℂ)‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [show (σ + t * I + 1 : ℂ) = ((σ + 1 : ℝ) : ℂ) + t * I by push_cast; ring, Complex.sq_norm,
      Complex.normSq_add_mul_I]
  have h3 : ‖(σ + t * I : ℂ)‖ ≤ ‖(σ + t * I + 1 : ℂ)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1, h2]; nlinarith
  have h4 : (1 + t ^ 2) / 4 ≤ ‖(σ + t * I : ℂ)‖ * ‖(σ + t * I + 1 : ℂ)‖ := by
    calc (1 + t ^ 2) / 4 ≤ ‖(σ + t * I : ℂ)‖ ^ 2 := by rw [h1]; nlinarith [sq_nonneg t]
      _ ≤ _ := by rw [sq]; gcongr
  rw [norm_div, norm_one, norm_mul]
  calc _ ≤ 1 / ((1 + t ^ 2) / 4) := one_div_le_one_div_of_le (by positivity) h4
    _ = _ := by field_simp

lemma ne_zero_of_re {s : ℂ} (hs : 0 < s.re) : s * (s + 1) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rintro rfl; simp at hs
  · intro h
    have := congrArg re h
    simp at this; linarith

private lemma continuous_kernel {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ => 1 / ((σ + t * I : ℂ) * (σ + t * I + 1)) :=
  Continuous.div continuous_const (by fun_prop) fun t => ne_zero_of_re (by simpa using hσ)

lemma integrable_kernel {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Integrable fun t : ℝ => 1 / ((σ + t * I : ℂ) * (σ + t * I + 1)) :=
  (integrable_inv_one_add_sq.const_mul 4).mono' (continuous_kernel (by linarith)).aestronglyMeasurable
    (.of_forall fun t => norm_inv_mul_add_one_le hσ t)

private lemma continuousAt_indicator_Ioc {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) (h1 : g 1 = 0) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (indicator (Ioc 0 1) g) u := by
  have hc : ContinuousAt (fun v => g (min v 1)) u := by
    refine ContinuousAt.comp (f := fun v => min v 1) ?_ (by fun_prop)
    exact hg.continuousAt (Ioi_mem_nhds (lt_min hu one_pos))
  refine hc.congr ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  by_cases h : v ≤ 1
  · rw [indicator_of_mem (show v ∈ Ioc (0 : ℝ) 1 from ⟨hv, h⟩), min_eq_left h]
  · rw [indicator_of_notMem (fun h' => h h'.2), min_eq_right (not_le.1 h).le, h1]

private lemma HasMellin.congr' {f g : ℝ → ℂ} {s m m' : ℂ} (h : HasMellin f s m) (h1 : g = f) (h2 : m' = m) :
    HasMellin g s m' := h1 ▸ h2 ▸ h

private lemma integral_eq_of_mellin {g : ℝ → ℂ} {F : ℂ → ℂ} {σ : ℝ} (hg : ContinuousOn g (Ioi 0)) (h1 : g 1 = 0)
    (hm : ∀ s : ℂ, s.re = σ → HasMellin (indicator (Ioc 0 1) g) s (F s))
    (hF : Integrable fun t : ℝ => F (σ + t * I)) {u : ℝ} (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(σ + t * I)) * F (σ + t * I) = 2 * Real.pi * indicator (Ioc 0 1) g u := by
  have e : ∀ t : ℝ, mellin (indicator (Ioc 0 1) g) (σ + t * I) = F (σ + t * I) := fun t =>
    (hm _ (by simp)).2
  have h := mellinInv_mellin_eq σ (indicator (Ioc 0 1) g) hu (hm σ (by simp)).1
    (by unfold VerticalIntegrable; simpa only [e] using hF) (continuousAt_indicator_Ioc hg h1 hu)
  rw [← h, mellinInv]
  simp only [e, smul_eq_mul, Complex.real_smul]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero this), one_mul]

theorem integral_cpow_kernel {σ : ℝ} (hσ : 1 / 2 ≤ σ) {u : ℝ} (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(σ + t * I)) * (1 / ((σ + t * I) * (σ + t * I + 1))) =
      2 * Real.pi * (max (1 - u) 0 : ℝ) := by
  have h := integral_eq_of_mellin (g := fun v => 1 - (v : ℂ) ^ (1 : ℂ)) (F := fun s => 1 / (s * (s + 1))) (σ := σ)
    (by simp only [cpow_one]; fun_prop) (by simp) ?_ (integrable_kernel hσ) hu
  · rw [h]
    by_cases h1 : u ≤ 1
    · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, h1⟩), max_eq_left (by linarith)]; simp
    · rw [indicator_of_notMem (fun h' => h1 h'.2), max_eq_right (by linarith)]; simp
  · intro s hs
    have a := hasMellin_one_Ioc (s := s) (by linarith)
    have b := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
    have c := hasMellin_sub a.1 b.1
    rw [a.2, b.2] at c
    have hne := ne_zero_of_re (s := s) (by linarith)
    refine HasMellin.congr' c ?_ ?_
    · ext v
      by_cases hv : v ∈ Ioc (0 : ℝ) 1 <;> simp [hv]
    · have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      field_simp; ring

lemma norm_sub_ge {σ t : ℝ} {ρ : ℂ} (h : ρ.re ≤ 1) : σ - 1 ≤ ‖(σ + t * I : ℂ) - ρ‖ := by
  refine le_trans ?_ (re_le_norm _)
  simp; linarith

private lemma integrable_pole_kernel {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ} (h : ρ.re ≤ 1) :
    Integrable fun t : ℝ => 1 / (σ + t * I - ρ) * (1 / ((σ + t * I : ℂ) * (σ + t * I + 1))) := by
  refine (integrable_kernel (by linarith)).bdd_mul (c := 1 / (σ - 1)) ?_ (.of_forall fun t => ?_)
  · refine (Continuous.div continuous_const (by fun_prop) fun t h0 => ?_).aestronglyMeasurable
    have := norm_sub_ge (σ := σ) (t := t) h
    rw [h0, norm_zero] at this; linarith
  · rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by linarith) (norm_sub_ge h)

theorem integral_cpow_pole_kernel {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ} (h0 : 0 < ρ.re) (h : ρ.re ≤ 1) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) :
    ∫ t : ℝ, (u : ℂ) ^ (-(σ + t * I)) * (1 / (σ + t * I - ρ) * (1 / ((σ + t * I) * (σ + t * I + 1)))) =
      2 * Real.pi * (1 / (ρ * (ρ + 1)) * (u : ℂ) ^ (-ρ) - 1 / ρ + 1 / (ρ + 1) * u) := by
  have hρ := ne_zero_of_re h0
  have r1 := left_ne_zero_of_mul hρ
  have r2 := right_ne_zero_of_mul hρ
  have h := integral_eq_of_mellin
    (g := fun v => (1 / (ρ * (ρ + 1))) • (v : ℂ) ^ (-ρ) - (1 / ρ) • 1 + (1 / (ρ + 1)) • (v : ℂ) ^ (1 : ℂ))
    (F := fun s => 1 / (s - ρ) * (1 / (s * (s + 1)))) (σ := σ) ?_ ?_ ?_ (integrable_pole_kernel hσ h) hu
  · rw [h, indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, hu1⟩)]; simp
  · simp only [cpow_one, smul_eq_mul]
    refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.mul continuousOn_const ?_) continuousOn_const)
      (by fun_prop)
    exact fun v hv => (continuousAt_ofReal_cpow_const v (-ρ) (.inr (ne_of_gt hv))).continuousWithinAt
  · simp only [ofReal_one, one_cpow, smul_eq_mul]; field_simp; ring
  · intro s hs
    have a := hasMellin_cpow_Ioc (-ρ) (s := s) (by simp; linarith)
    have b := hasMellin_one_Ioc (s := s) (by linarith)
    have c := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
    have a' := hasMellin_const_smul a.1 (1 / (ρ * (ρ + 1)))
    have b' := hasMellin_const_smul b.1 (1 / ρ)
    have c' := hasMellin_const_smul c.1 (1 / (ρ + 1))
    have d := hasMellin_sub a'.1 b'.1
    have e := hasMellin_add d.1 c'.1
    rw [d.2, a'.2, b'.2, c'.2, a.2, b.2, c.2] at e
    have hne := ne_zero_of_re (s := s) (by linarith)
    refine HasMellin.congr' e ?_ ?_
    · ext v
      by_cases hv : v ∈ Ioc (0 : ℝ) 1 <;> simp [hv]
    · have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      have h3 : s - ρ ≠ 0 := fun h' => by
        have := congrArg re h'
        simp at this; linarith
      simp only [smul_eq_mul, ← sub_eq_add_neg]
      field_simp; ring

end Science.Perron
