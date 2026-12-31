import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Ineq

open Complex Set

namespace Science.ZeroFreeRegion

theorem norm_one_div_sub_le {w : ℂ} {d y K : ℝ} (hy : 0 < y) (hw : y ≤ w.re) (hd : 0 ≤ d)
    (hK : d ≤ K * y) : ‖1 / w - 1 / (w + d)‖ ≤ (1 + K) * (1 / (w + d)).re := by
  have h1 : y ≤ ‖w‖ := hw.trans (re_le_norm w)
  have h2 : 0 < ‖w‖ := by linarith
  have h3 : d ≤ (w + d).re := by simp; linarith
  have h4 : 0 < ‖w + d‖ := lt_of_lt_of_le (by simp; linarith) (re_le_norm _)
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left (hd.trans hK) hy
  have h5 : ‖w + d‖ ≤ (1 + K) * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg hd]
    nlinarith
  have e : 1 / w - 1 / (w + d) = d / (w * (w + d)) := by
    have := norm_pos_iff.1 h2
    have := norm_pos_iff.1 h4
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hd, one_div, inv_re, normSq_eq_norm_sq,
    ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc d * ‖w + d‖ ^ 2 = d * (‖w + d‖ * ‖w + d‖) := by ring
    _ ≤ (w + d).re * ((1 + K) * ‖w‖ * ‖w + d‖) := by
      gcongr
      linarith
    _ = _ := by ring

theorem norm_natCast_div_le {m : ℕ} (hm : m ≤ 1) {w : ℂ} {x : ℝ} (hx : 0 < x) (hw : x ≤ ‖w‖) :
    ‖(m : ℂ) / w‖ ≤ 1 / x := by
  rw [norm_div, norm_natCast]
  gcongr
  exact_mod_cast hm

theorem IsLFunction.norm_logDeriv_le {θ A D Q : ℝ} {δ : ℕ} {E : ℂ → ℂ} {b : ℕ → ℂ}
    (h : IsLFunction θ A D Q δ E b) {s : ℂ} {l : ℝ} (hl : 1 / 2 ≤ l)
    (hs : 1 + 1 / (2 * l) ≤ s.re) : ‖logDeriv E s‖ ≤ (2 + 16 * |D|) * l := by
  have hx : 0 < 1 / (2 * l) := by positivity
  have h1 := h.norm_LSeries_le (s := s) (by linarith)
  have h2 := norm_natCast_div_le h.delta_le (w := s - 1) hx
    (le_trans (by rw [sub_re, one_re]; linarith) (re_le_norm _))
  have h3 : 4 / (s.re - 1) ≤ 4 / (1 / (2 * l)) := by gcongr; linarith
  rw [div_div_eq_mul_div, div_one] at h2 h3
  rw [h.logDeriv_eq (by linarith), abs_of_nonneg h.coeff_nonneg]
  have h4 : D * (4 + 4 / (s.re - 1)) ≤ D * (16 * l) :=
    mul_le_mul_of_nonneg_left (by linarith) h.coeff_nonneg
  have := norm_sub_le ((δ : ℂ) / (s - 1)) (LSeries b s)
  linarith

private theorem exists_logDeriv_sub_bound {θ c₀ : ℝ} (A D : ℝ) (hθ : θ < 1) (hc₀ : 0 < c₀) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ c₀ ∧ c < (1 - θ) * Real.log 2 ∧ 0 < C ∧
      ∀ (Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ), IsLFunction θ A D Q δ E b →
      ∀ β : ℝ, β ≤ 1 → analyticOrderNatAt E β ≤ 1 → (∀ s ∈ region c₀ Q, E s = 0 → s = β) →
      ∀ s ∈ region c Q, E s ≠ 0 →
        ‖logDeriv E s - (analyticOrderNatAt E β : ℂ) / (s - β)‖ ≤ C * ell Q s.im := by
  classical
  obtain ⟨C₀, hC₀, H⟩ := exists_local_zeros (θ := θ) (θ₁ := (θ + 1) / 2) (θ₂ := (θ + 3) / 4) A D
    (by linarith) (by linarith) (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ / 4 ∧ c < (1 - (θ + 3) / 4) * Real.log 2 := by
    have : 0 < (1 - (θ + 3) / 4) * Real.log 2 := mul_pos (by linarith) h2
    exact ⟨min (c₀ / 4) ((1 - (θ + 3) / 4) * Real.log 2 / 2), lt_min (by linarith) (by linarith),
      min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨μ, hμ, hμ1, hμ2⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ ≤ (1 - θ) / 4 :=
    ⟨min 1 ((1 - θ) / 4), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 + 16 * |D| := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / (2 * c) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨c, 2 * C₀ + C₁ + (1 + K) * (C₀ + C₁) + 2 + 2 / μ, hc, by linarith, by nlinarith,
    by positivity, fun Q δ E b h β hβ hm huniq s hs hs0 => ?_⟩
  have hQ := h.one_le
  have hl := half_le_ell hQ s.im
  have hθ₂ := lt_re_of_mem_region hc.le hc2 hQ hs
  simp only [region, mem_ofPred_eq] at hs
  obtain ⟨Z, hZ, -, hb⟩ := H Q δ E b h s.im
  have hreg : ∀ ρ ∈ Z.erase β, ρ.re ≤ 1 - 2 * (c / ell Q s.im) := by
    intro ρ hρ
    obtain ⟨hne, hρ⟩ := Finset.mem_erase.1 hρ
    obtain ⟨-, a2, a3⟩ := (hZ ρ).1 hρ
    have a4 : ¬(1 - c₀ / ell Q ρ.im ≤ ρ.re) := fun hh => hne (huniq ρ hh a3)
    have a5 : ell Q ρ.im ≤ 2 * ell Q s.im := ell_le_two_mul hQ (by
      have := abs_sub_abs_le_abs_sub ρ.im s.im
      have := abs_nonneg s.im
      linarith)
    have a6 := ell_pos hQ ρ.im
    have a7 : 4 * c / (2 * ell Q s.im) ≤ c₀ / ell Q ρ.im := by gcongr; linarith
    have a8 : 4 * c / (2 * ell Q s.im) = 2 * (c / ell Q s.im) := by field_simp; norm_num
    linarith [not_le.1 a4]
  generalize ell Q s.im = l at *
  have hl0 : 0 < l := by linarith
  have hx : 0 < 1 / (2 * l) := by positivity
  have hx1 : 1 / (2 * l) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hxx : 1 / (1 / (2 * l)) = 2 * l := by simp
  have p1 : 0 ≤ C₀ * l := by positivity
  have p2 : 0 ≤ (1 + K) * ((C₀ + C₁) * l) := by positivity
  have p3 : 1 / μ ≤ 2 / μ * l := by
    rw [div_mul_eq_mul_div]; gcongr; linarith
  have p4 : 0 < 1 / μ := by positivity
  rw [show (2 * C₀ + C₁ + (1 + K) * (C₀ + C₁) + 2 + 2 / μ) * l
    = 2 * (C₀ * l) + C₁ * l + (1 + K) * ((C₀ + C₁) * l) + 2 * l + 2 / μ * l by ring]
  rcases le_or_gt (1 + 1 / (2 * l)) s.re with h1 | h1
  · have a1 := h.norm_logDeriv_le hl h1
    have a2 := norm_natCast_div_le hm (w := s - β) hx
      (le_trans (by rw [sub_re, ofReal_re]; linarith) (re_le_norm _))
    rw [← hC₁] at a1
    have := norm_sub_le (logDeriv E s) ((analyticOrderNatAt E β : ℂ) / (s - β))
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 + 1 / (2 * l) - s.re := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by linarith
  have hy : 0 < c / l := by positivity
  have hdK : d ≤ K * (c / l) := by
    have : K * (c / l) = c / l + 1 / (2 * l) := by rw [hK]; field_simp
    linarith
  have hre : (s + d).re = 1 + 1 / (2 * l) := by rw [add_re, ofReal_re]; linarith
  have a1 := h.norm_logDeriv_le hl hre.ge
  rw [← hC₁] at a1
  have b0 := hb s rfl hθ₂.le (by linarith) hs0
  have b1 := hb (s + d) (by simp) (by linarith) (by linarith) (h.ne_zero (by linarith))
  have e2 : ∀ (n : ℕ) (z : ℂ), ((n : ℂ) / z).re = n * (1 / z).re := by
    intro n z
    rw [div_eq_mul_one_div, ← ofReal_natCast, re_ofReal_mul]
  have b2 : ∑ ρ ∈ Z.erase β, (analyticOrderNatAt E ρ : ℝ) * (1 / (s + d - ρ)).re
      ≤ (C₀ + C₁) * l := by
    have t1 := (abs_le.1 ((abs_re_le_norm _).trans b1)).1
    have t2 := (re_le_norm _).trans a1
    rw [sub_re, re_sum] at t1
    simp only [e2] at t1
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun ρ hρ _ => mul_nonneg (by positivity) (re_one_div_nonneg ?_)) (by linarith)
    have := h.re_le_one ((hZ ρ).1 hρ).2.2
    rw [sub_re]; linarith
  have b3 : ‖∑ ρ ∈ Z.erase β, (analyticOrderNatAt E ρ : ℂ) / (s - ρ)
      - ∑ ρ ∈ Z.erase β, (analyticOrderNatAt E ρ : ℂ) / (s + d - ρ)‖
      ≤ (1 + K) * ((C₀ + C₁) * l) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left b2 (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have := norm_one_div_sub_le (w := s - ρ) hy (by rw [sub_re]; linarith [hreg ρ hρ]) hd0 hdK
    rw [div_eq_mul_one_div _ (s - ρ), div_eq_mul_one_div _ (s + d - ρ), ← mul_sub, norm_mul,
      norm_natCast, mul_left_comm, add_sub_right_comm]
    gcongr
  by_cases hZβ : (β : ℂ) ∈ Z
  · rw [← Finset.add_sum_erase Z _ hZβ] at b0 b1
    have a2 := norm_natCast_div_le hm (w := s + d - β) hx
      (le_trans (by rw [sub_re, ofReal_re]; linarith) (re_le_norm _))
    have t := norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le b0 b1) a1)
      b3) a2
    refine le_trans (le_of_eq ?_) (t.trans (by linarith))
    congr 1
    ring
  · rw [Finset.erase_eq_of_notMem hZβ] at b3
    have a2 : ‖(analyticOrderNatAt E β : ℂ) / (s - β)‖ ≤ 1 / μ := by
      rcases eq_or_ne (analyticOrderNatAt E β) 0 with h0 | h0
      · simp [h0, hμ.le]
      refine norm_natCast_div_le hm hμ ?_
      have h0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero h0
      rw [hZ] at hZβ
      by_cases h3 : (θ + 1) / 2 ≤ β
      · have h4 : ¬|(β : ℂ).im - s.im| ≤ 1 := fun hh => hZβ ⟨by simpa using h3, hh, h0⟩
        refine le_trans ?_ (abs_im_le_norm _)
        rw [sub_im, abs_sub_comm]
        linarith [not_le.1 h4]
      · refine le_trans ?_ (re_le_norm _)
        rw [sub_re, ofReal_re]
        linarith [not_le.1 h3]
    have t := norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le b0 b1) a1)
      b3) a2
    refine le_trans (le_of_eq ?_) (t.trans (by linarith))
    congr 1
    ring

theorem exists_logDeriv_bound {θ c₀ : ℝ} (A D : ℝ) (hθ : θ < 1) (hc₀ : 0 < c₀) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ c₀ ∧ c < (1 - θ) * Real.log 2 ∧ 0 < C ∧
      ∀ (Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ), IsLFunction θ A D Q δ E b →
      (ZeroFree c₀ Q E → ∀ s ∈ region c Q, ‖logDeriv E s‖ ≤ C * ell Q s.im) ∧
      (∀ β : ℝ, θ < β → ExceptionalZero c₀ Q E β → ∀ s ∈ region c Q, s ≠ β →
        ‖logDeriv E s - 1 / (s - β)‖ ≤ C * ell Q s.im) := by
  obtain ⟨c, C, h1, h2, h3, h4, H⟩ := exists_logDeriv_sub_bound A D hθ hc₀
  refine ⟨c, C, h1, h2, h3, h4, fun Q δ E b h => ⟨fun hz s hs => ?_, fun β hβ hz s hs hne => ?_⟩⟩
  · have h0 : analyticOrderNatAt E ((1 : ℝ) : ℂ) = 0 := by
      by_contra hh
      exact hz _ (mem_region_of_one_le hc₀.le h.one_le (by simp))
        (apply_eq_zero_of_analyticOrderNatAt_ne_zero hh)
    have := H Q δ E b h 1 le_rfl (by omega) (fun s hs h0 => absurd h0 (hz s hs)) s hs
      (hz s (region_mono h1.le h2 h.one_le le_rfl hs))
    rwa [h0, Nat.cast_zero, zero_div, sub_zero] at this
  · have h0 : analyticOrderNatAt E β = 1 := by
      rw [analyticOrderNatAt, (h.analytic β (by simpa using hβ)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        hz.zero hz.simple]
      rfl
    have := H Q δ E b h β (by simpa using h.re_le_one hz.zero) h0.le hz.unique s hs
      fun h0 => hne (hz.unique s (region_mono h1.le h2 h.one_le le_rfl hs) h0)
    rwa [h0, Nat.cast_one] at this

end Science.ZeroFreeRegion
