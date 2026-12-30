import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Basic
import Gln.ForMathlib.Analysis.ZerosInDisc.LogDeriv

open Complex Set Metric

namespace Science.ZeroFreeRegion

variable {θ A D Q : ℝ} {δ : ℕ} {E : ℂ → ℂ} {b : ℕ → ℂ}

private theorem IsLFunction.norm_LSeries_div_log_le_of_two_le (h : IsLFunction θ A D Q δ E b) {s : ℂ}
    (hs : 2 ≤ s.re) : ‖LSeries (fun n => b n / (Real.log n : ℂ)) s‖ ≤ |D| := by
  refine (h.norm_LSeries_div_log_le (by linarith)).trans ?_
  have h1 : 0 < s.re - 1 := by linarith
  have h2 : Real.log (s.re / (s.re - 1)) ≤ 1 := by
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ h1]
    linarith
  rw [abs_of_nonneg h.coeff_nonneg]
  exact mul_le_of_le_one_right h.coeff_nonneg h2

private theorem IsLFunction.exp_le_norm (h : IsLFunction θ A D Q δ E b) {s : ℂ} (hs : 2 ≤ s.re) :
    Real.exp (-|D|) ≤ ‖E s‖ := by
  rw [h.eq_exp s (by linarith), norm_mul, norm_pow, norm_exp]
  have h1 : 1 ≤ ‖s - 1‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp; linarith
  have h2 := (abs_re_le_norm _).trans (h.norm_LSeries_div_log_le_of_two_le hs)
  have h3 := one_le_pow₀ (n := δ) h1
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le h3)
  exact Real.exp_le_exp.2 (abs_le.1 h2).1

private theorem IsLFunction.norm_le_exp (h : IsLFunction θ A D Q δ E b) {B t : ℝ} (hB : 0 ≤ B) {z : ℂ}
    (h1 : θ < z.re) (h2 : z.re ≤ B) (h3 : |z.im - t| ≤ B) :
    ‖E z‖ ≤ Real.exp ((|A| + 1) * (ell Q t + B) + |D|) := by
  have hQ := h.one_le
  have ht := abs_nonneg t
  have hl := ell_pos hQ t
  have hc := two_le_cond hQ t
  have hi : |z.im| ≤ |t| + B := by
    have := abs_sub_abs_le_abs_sub z.im t
    linarith
  have hX : Q * (|t| + 2) * (1 + B) ≤ Real.exp (ell Q t + B) := by
    rw [Real.exp_add, ell, Real.exp_log (by linarith)]
    gcongr
    linarith [Real.add_one_le_exp B]
  have hA := abs_nonneg A
  have hD := abs_nonneg D
  have hBt : 0 ≤ B * |t| := by positivity
  rcases le_or_gt z.re 2 with h4 | h4
  · have hc' := two_le_cond hQ z.im
    refine (h.growth z h1 h4).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self A)).trans ?_
    have : Q * (|z.im| + 2) ≤ Real.exp (ell Q t + B) := by
      refine le_trans ?_ hX
      rw [mul_assoc]
      gcongr
      nlinarith
    refine (Real.rpow_le_rpow (by linarith) this hA).trans ?_
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.2
    nlinarith
  · rw [h.eq_exp z (by linarith), norm_mul, norm_pow, norm_exp]
    have h5 := (re_le_norm _).trans (h.norm_LSeries_div_log_le_of_two_le h4.le)
    have h6 : ‖z - 1‖ ≤ Real.exp (ell Q t + B) := by
      refine le_trans ?_ hX
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, one_re, sub_im, one_im, sub_zero]
      rw [abs_of_pos (by linarith)]
      have : (|t| + 2) * (1 + B) ≤ Q * (|t| + 2) * (1 + B) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hQ
      nlinarith
    have h7 : ‖z - 1‖ ^ δ ≤ Real.exp (ell Q t + B) := by
      have := h.delta_le
      interval_cases δ
      · simpa using (by linarith : 0 ≤ ell Q t + B)
      · simpa using h6
    rw [Real.exp_add]
    gcongr
    refine h7.trans (Real.exp_le_exp.2 ?_)
    nlinarith

theorem exists_local_zeros {θ θ₁ θ₂ : ℝ} (A D : ℝ) (h₁ : θ < θ₁) (h₂ : θ₁ < θ₂) (h₃ : θ₂ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ), IsLFunction θ A D Q δ E b →
      ∀ t : ℝ, ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ θ₁ ≤ ρ.re ∧ |ρ.im - t| ≤ 1 ∧ E ρ = 0) ∧
        (∑ ρ ∈ Z, (analyticOrderNatAt E ρ : ℝ)) ≤ C * ell Q t ∧
        ∀ s : ℂ, s.im = t → θ₂ ≤ s.re → s.re ≤ 2 → E s ≠ 0 →
          ‖logDeriv E s - ∑ ρ ∈ Z, (analyticOrderNatAt E ρ : ℂ) / (s - ρ)‖ ≤ C * ell Q t := by
  classical
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ θ₁ = θ + 3 * η := ⟨(θ₁ - θ) / 3, by linarith, by ring⟩
  obtain ⟨K, hK, hK'⟩ : ∃ K : ℝ, 2 ≤ K ∧ 1 ≤ η * (K - 1) := by
    refine ⟨2 + 1 / η, by simp [hη.le], ?_⟩
    have : η * (2 + 1 / η - 1) = η + 1 := by field_simp; ring
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = K - θ - η := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨C₀, hC₀, H⟩ := ZerosInDisc.exists_zeros_logDeriv (a := (K - θ₂) / R)
    (b := (K - θ₁ + η) / R) (div_pos (by linarith) hR0)
    (div_lt_div_of_pos_right (by linarith) hR0) ((div_lt_one hR0).2 (by linarith))
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ θ₂ - θ₁ :=
    ⟨min 1 (θ₂ - θ₁), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hA := abs_nonneg A
  have hD := abs_nonneg D
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (|A| + 1) * (1 + 2 * (K + R)) + 4 * |D| := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  refine ⟨C₀ * C₁ * (1 + 1 / m), by positivity, fun Q δ E b h t => ?_⟩
  have hl := half_le_ell h.one_le t
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|A| + 1) * (ell Q t + (K + R)) + 2 * |D| := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hM2 : M ≤ C₁ * ell Q t := by
    have e1 : 0 ≤ (|A| + 1) * (K + R) * (2 * ell Q t - 1) := by
      apply mul_nonneg (by positivity); linarith
    have e2 : 0 ≤ |D| * (2 * ell Q t - 1) := by
      apply mul_nonneg (by positivity); linarith
    rw [hM, hC₁]; nlinarith
  have hball : ∀ z ∈ closedBall ((K : ℂ) + t * I) R, |z.re - K| ≤ R ∧ |z.im - t| ≤ R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact ⟨by simpa using (abs_re_le_norm _).trans hz, by simpa using (abs_im_le_norm _).trans hz⟩
  have hc2 : 2 ≤ ((K : ℂ) + t * I).re := by simpa using hK
  obtain ⟨Z, hZ, hsum, hld⟩ := H E (K + t * I) R M hR0 hM1
    (h.analytic.mono fun z hz => by
      have := (abs_le.1 (hball z hz).1).1
      simp only [mem_ofPred_eq]; linarith)
    (h.ne_zero (by linarith)) (fun z hz => by
      obtain ⟨e1, e2⟩ := hball z hz
      have e3 := abs_le.1 e1
      refine (h.norm_le_exp (B := K + R) (t := t) (by linarith) (by linarith) (by linarith)
        (by linarith)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.exp_le_norm hc2) (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith))
  rw [div_mul_cancel₀ _ hR0.ne'] at hZ hld
  have hCM : C₀ * M ≤ C₀ * C₁ * ell Q t := by rw [mul_assoc]; gcongr
  have hCl : 0 ≤ C₀ * C₁ * ell Q t := by positivity
  refine ⟨Z.filter (fun ρ => θ₁ ≤ ρ.re ∧ |ρ.im - t| ≤ 1), fun ρ => ?_, ?_, ?_⟩
  · rw [Finset.mem_filter, hZ]
    refine ⟨fun ⟨⟨_, a⟩, c, d⟩ => ⟨c, d, a⟩, fun ⟨c, d, a⟩ => ⟨⟨?_, a⟩, c, d⟩⟩
    have e1 : ρ.re ≤ 1 := by
      by_contra hh
      exact h.ne_zero (not_le.1 hh) a
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by linarith), Complex.sq_norm,
      normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
    have e2 : (ρ.im - t) * (ρ.im - t) ≤ 1 := by
      have := abs_le.1 d
      nlinarith
    have e3 : (ρ.re - K) * (ρ.re - K) ≤ (K - θ₁) ^ 2 := by nlinarith
    have e4 : η * (K - 1) ≤ η * (K - θ₁) := by gcongr; linarith
    nlinarith
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity) (hsum.trans (hCM.trans ?_))
    have : 0 ≤ C₀ * C₁ * ell Q t * (1 / m) := by positivity
    linarith
  · intro s hst hs1 hs2 hs0
    have e1 := hld s (by
      rw [mem_closedBall, dist_eq_norm]
      have : s - (K + t * I) = ((s.re - K : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hst]
      rw [this, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith) hs0
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ => θ₁ ≤ ρ.re ∧ |ρ.im - t| ≤ 1)] at e1
    have e2 : ‖∑ ρ ∈ Z.filter (fun ρ => ¬(θ₁ ≤ ρ.re ∧ |ρ.im - t| ≤ 1)),
        (analyticOrderNatAt E ρ : ℂ) / (s - ρ)‖ ≤ C₀ * M / m := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (g := fun ρ => (analyticOrderNatAt E ρ : ℝ) / m)
        fun ρ hρ => ?_) ?_
      · rw [norm_div, norm_natCast]
        gcongr
        rcases not_and_or.1 (Finset.mem_filter.1 hρ).2 with h' | h'
        · refine le_trans ?_ (re_le_norm _)
          rw [sub_re]; linarith [not_le.1 h']
        · refine le_trans ?_ (abs_im_le_norm _)
          rw [sub_im, hst, abs_sub_comm]; linarith [not_le.1 h']
      · rw [← Finset.sum_div]
        gcongr
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity) hsum
    have e3 := norm_add_le_of_le e1 e2
    rw [← sub_sub, sub_add_cancel] at e3
    refine e3.trans ?_
    have e4 : C₀ * M / R ≤ C₀ * M := div_le_self (by positivity) hR1
    have e5 : C₀ * M / m ≤ C₀ * C₁ * ell Q t / m := by gcongr
    have e6 : C₀ * C₁ * (1 + 1 / m) * ell Q t
        = C₀ * C₁ * ell Q t + C₀ * C₁ * ell Q t / m := by ring
    linarith

end Science.ZeroFreeRegion
