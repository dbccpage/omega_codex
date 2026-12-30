import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Local

open Complex Set

namespace Science.ZeroFreeRegion

variable {θ A D Q : ℝ} {δ : ℕ} {E : ℂ → ℂ} {b : ℕ → ℂ}

theorem ell_zero_le (hQ : 1 ≤ Q) (t : ℝ) : ell Q 0 ≤ ell Q t :=
  ell_mono hQ le_rfl (by simp)

theorem ell_le_two_mul (hQ : 1 ≤ Q) {t t' : ℝ} (h : |t'| ≤ 2 * |t| + 2) :
    ell Q t' ≤ 2 * ell Q t := by
  have h1 := two_le_cond hQ t
  have h2 := two_le_cond hQ t'
  have h3 := abs_nonneg t
  rw [ell, ell, show (2 : ℝ) * Real.log (Q * (|t| + 2)) = Real.log ((Q * (|t| + 2)) ^ 2) by simp]
  refine Real.log_le_log (by linarith) ?_
  calc Q * (|t'| + 2) ≤ Q * (|t| + 2) * 2 := by nlinarith
    _ ≤ Q * (|t| + 2) * (Q * (|t| + 2)) := by gcongr
    _ = _ := by ring

theorem re_one_div_nonneg {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (1 / z).re := by
  rw [one_div, inv_re]
  exact div_nonneg hz (normSq_nonneg _)

theorem IsLFunction.re_le_one (h : IsLFunction θ A D Q δ E b) {ρ : ℂ} (h0 : E ρ = 0) :
    ρ.re ≤ 1 := not_lt.1 fun hh => h.ne_zero hh h0

theorem IsLFunction.one_le_order (h : IsLFunction θ A D Q δ E b) (hθ : θ < 1) {ρ : ℂ}
    (hρ : θ < ρ.re) (h0 : E ρ = 0) : 1 ≤ analyticOrderNatAt E ρ := by
  have h1 := h.analyticOrderAt_ne_top hθ hρ
  have h2 : analyticOrderAt E ρ ≠ 0 := (h.analytic ρ hρ).analyticOrderAt_ne_zero.2 h0
  rw [← Nat.cast_analyticOrderNatAt h1] at h2
  exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h2)

theorem exists_re_LSeries_le (A D : ℝ) (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ), IsLFunction θ A D Q δ E b →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ∀ T : Finset ℂ,
      (∀ ρ ∈ T, (θ + 1) / 2 ≤ ρ.re ∧ |ρ.im - s.im| ≤ 1 ∧ E ρ = 0) →
      (LSeries b s).re ≤ δ * (1 / (s - 1)).re
        - ∑ ρ ∈ T, (analyticOrderNatAt E ρ : ℝ) * (1 / (s - ρ)).re + C * ell Q s.im := by
  obtain ⟨C, hC, H⟩ := exists_local_zeros (θ := θ) (θ₁ := (θ + 1) / 2) (θ₂ := (θ + 3) / 4) A D
    (by linarith) (by linarith) (by linarith)
  refine ⟨C, hC, fun Q δ E b h s h1 h2 T hT => ?_⟩
  obtain ⟨Z, hZ, -, hb⟩ := H Q δ E b h s.im
  have e1 := (abs_le.1 ((abs_re_le_norm _).trans
    (hb s rfl (by linarith) h2 (h.ne_zero h1)))).1
  rw [h.logDeriv_eq h1, sub_re, sub_re, re_sum] at e1
  have e2 : ∀ (n : ℕ) (z : ℂ), ((n : ℂ) / z).re = n * (1 / z).re := by
    intro n z
    rw [div_eq_mul_one_div, ← ofReal_natCast, re_ofReal_mul]
  simp only [e2] at e1
  have e3 : ∑ ρ ∈ T, (analyticOrderNatAt E ρ : ℝ) * (1 / (s - ρ)).re
      ≤ ∑ ρ ∈ Z, (analyticOrderNatAt E ρ : ℝ) * (1 / (s - ρ)).re := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => (hZ ρ).2 (hT ρ hρ))
      fun ρ hρ _ => mul_nonneg (by positivity) (re_one_div_nonneg ?_)
    have := h.re_le_one ((hZ ρ).1 hρ).2.2
    rw [sub_re]; linarith
  linarith

theorem IsLFunction.hasSum_twist (h : IsLFunction θ A D Q δ E b) {σ : ℝ} (hσ : 1 < σ) (w : ℂ)
    (hw : w.re = 0) :
    HasSum (fun n : ℕ => b n * (n : ℂ) ^ (-w) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ))
      (LSeries b (σ + w)) := by
  have h1 := (h.summable (s := σ + w) (by simpa [hw] using hσ)).hasSum
  convert h1 using 2 with n
  · rcases eq_or_ne n 0 with rfl | hn
    · have : σ ≠ 0 := by linarith
      simp [this]
    · rw [LSeries.term_of_ne_zero hn, ofReal_cpow (by positivity), div_eq_mul_inv, ← cpow_neg,
        mul_assoc, ofReal_natCast, ← cpow_add _ _ (by exact_mod_cast hn)]
      congr 2
      push_cast
      ring
  · rfl

theorem IsLFunction.hasSum_real (h : IsLFunction θ A D Q δ E b) {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ => b n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) (LSeries b σ) := by
  simpa using h.hasSum_twist hσ 0 rfl

theorem re_nonneg_of_hasSum {f : ℕ → ℂ} {σ : ℝ} {S : ℂ}
    (h : HasSum (fun n : ℕ => f n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) S) (hf : ∀ n, 0 ≤ (f n).re) :
    0 ≤ S.re := by
  refine (hasSum_re h).nonneg fun n => ?_
  rw [re_mul_ofReal]
  exact mul_nonneg (hf n) (by positivity)

theorem re_one_div_eq (x y : ℝ) : (1 / ((x : ℂ) + y * I)).re = x / (x ^ 2 + y ^ 2) := by
  rw [one_div, inv_re, normSq_add_mul_I]
  simp

theorem exists_three_four_one_ineq (A D : ℝ) (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (δ₀ δ₁ δ₂ : ℕ) (E₀ E₁ E₂ : ℂ → ℂ) (b₀ b₁ b₂ : ℕ → ℂ),
      IsLFunction θ A D Q δ₀ E₀ b₀ → IsLFunction θ A D Q δ₁ E₁ b₁ → IsLFunction θ A D Q δ₂ E₂ b₂ →
      (∀ (n : ℕ) (t : ℝ),
        0 ≤ (3 * b₀ n + 4 * b₁ n * (n : ℂ) ^ (-(t * I)) + b₂ n * (n : ℂ) ^ (-(2 * t * I))).re) →
      ∀ ρ : ℂ, (θ + 1) / 2 ≤ ρ.re → E₁ ρ = 0 → ∀ x : ℝ, 0 < x → x ≤ 1 →
      4 / (x + (1 - ρ.re)) ≤ 3 / x + 4 * δ₁ * (x / (x ^ 2 + ρ.im ^ 2))
        + δ₂ * (x / (x ^ 2 + (2 * ρ.im) ^ 2)) + C * ell Q ρ.im := by
  obtain ⟨C, hC, H⟩ := exists_re_LSeries_le A D hθ
  refine ⟨9 * C, by positivity, fun Q δ₀ δ₁ δ₂ E₀ E₁ E₂ b₀ b₁ b₂ h₀ h₁ h₂ hpos ρ hρ h0 x hx hx1 => ?_⟩
  have hσ : 1 < 1 + x := by linarith
  have s0 := h₀.hasSum_real hσ
  have s1 := h₁.hasSum_twist hσ (ρ.im * I) (by simp)
  have s2 := h₂.hasSum_twist hσ (2 * ρ.im * I) (by simp)
  have p := re_nonneg_of_hasSum (σ := 1 + x)
    (HasSum.congr_fun (((s0.mul_left 3).add (s1.mul_left 4)).add s2) (g := fun n : ℕ =>
      (3 * b₀ n + 4 * b₁ n * (n : ℂ) ^ (-(ρ.im * I)) + b₂ n * (n : ℂ) ^ (-(2 * ρ.im * I)))
        * (((n : ℝ) ^ (-(1 + x)) : ℝ) : ℂ)) fun n => by ring) (fun n => hpos n ρ.im)
  have a0 := H Q δ₀ E₀ b₀ h₀ (1 + x : ℝ) (by simpa) (by simp; linarith) ∅ (by simp)
  have a1 := H Q δ₁ E₁ b₁ h₁ ((1 + x : ℝ) + ρ.im * I) (by simpa) (by simp; linarith) {ρ}
    (by simpa using ⟨hρ, h0⟩)
  have a2 := H Q δ₂ E₂ b₂ h₂ ((1 + x : ℝ) + 2 * ρ.im * I) (by simpa) (by simp; linarith) ∅
    (by simp)
  have hβ := h₁.re_le_one h0
  have hm : (1 : ℝ) ≤ analyticOrderNatAt E₁ ρ := by
    exact_mod_cast h₁.one_le_order hθ (by linarith) h0
  have hd : (δ₀ : ℝ) ≤ 1 := by exact_mod_cast h₀.delta_le
  have r0 : ((1 + x : ℝ) : ℂ) - 1 = (x : ℂ) + (0 : ℝ) * I := by push_cast; ring
  have r1 : ((1 + x : ℝ) : ℂ) + ρ.im * I - 1 = (x : ℂ) + ρ.im * I := by push_cast; ring
  have r2 : ((1 + x : ℝ) : ℂ) + 2 * ρ.im * I - 1 = (x : ℂ) + (2 * ρ.im : ℝ) * I := by
    push_cast; ring
  have r3 : ((1 + x : ℝ) : ℂ) + ρ.im * I - ρ = ((x + (1 - ρ.re) : ℝ) : ℂ) + (0 : ℝ) * I := by
    apply Complex.ext <;> simp
    ring
  have i0 : ((1 + x : ℝ) : ℂ).im = 0 := by simp
  have i1 : (((1 + x : ℝ) : ℂ) + ρ.im * I).im = ρ.im := by simp
  have i2 : (((1 + x : ℝ) : ℂ) + 2 * ρ.im * I).im = 2 * ρ.im := by simp
  rw [Finset.sum_empty, r0, re_one_div_eq, i0] at a0
  rw [Finset.sum_singleton, r1, r3, re_one_div_eq, re_one_div_eq, i1] at a1
  rw [Finset.sum_empty, r2, re_one_div_eq, i2] at a2
  have l0 : C * ell Q 0 ≤ C * ell Q ρ.im := by gcongr; exact ell_zero_le h₀.one_le _
  have l2 : C * ell Q (2 * ρ.im) ≤ C * (2 * ell Q ρ.im) := by
    gcongr
    exact ell_le_two_mul h₀.one_le (by rw [abs_mul]; simp)
  have hy : 0 < x + (1 - ρ.re) := by linarith
  have q : ∀ y : ℝ, 0 < y → y / (y ^ 2 + 0 ^ 2) = 1 / y := fun y hy => by
    rw [zero_pow two_ne_zero, add_zero]; field_simp
  rw [q _ hx] at a0
  rw [q _ hy] at a1
  have w0 : δ₀ * (1 / x) ≤ 1 / x := mul_le_of_le_one_left (by positivity) hd
  have w1 : 1 / (x + (1 - ρ.re)) ≤ analyticOrderNatAt E₁ ρ * (1 / (x + (1 - ρ.re))) :=
    le_mul_of_one_le_left (by positivity) hm
  simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at p
  rw [div_eq_mul_one_div 4, div_eq_mul_one_div 3]
  linarith

end Science.ZeroFreeRegion
