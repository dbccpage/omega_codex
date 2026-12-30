import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Ineq

open Complex Set

namespace Science.ZeroFreeRegion

private theorem exists_kappa {θ C : ℝ} (hθ : θ < 1) (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 100 ∧ C * κ ≤ 1 / 200 ∧ κ / 8 < (1 - (θ + 1) / 2) * Real.log 2 ∧
      κ / 8 < (1 - θ) * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < (1 - (θ + 1) / 2) * Real.log 2 := mul_pos (by linarith) h2
  have h4 : 0 < min (min (1 / 100) (1 / 200 / C)) ((1 - (θ + 1) / 2) * Real.log 2) :=
    lt_min (lt_min (by norm_num) (by positivity)) h3
  have h5 := min_le_right (min (1 / 100) (1 / 200 / C)) ((1 - (θ + 1) / 2) * Real.log 2)
  refine ⟨_, h4, (min_le_left _ _).trans (min_le_left _ _), ?_, by linarith, by nlinarith⟩
  rw [← le_div_iff₀' hC]
  exact (min_le_left _ _).trans (min_le_right _ _)

private theorem scale_facts {κ C l : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hC : C * κ ≤ 1 / 200)
    (hl : 1 / 2 ≤ l) : 0 < κ / l ∧ κ / l ≤ 1 / 50 ∧ C * l ≤ 1 / 200 * (1 / (κ / l)) := by
  have : 0 < l := by linarith
  refine ⟨by positivity, by rw [div_le_iff₀ this]; linarith, ?_⟩
  rw [one_div_div, ← mul_div_assoc, le_div_iff₀ hκ]
  nlinarith

private theorem one_sub_re_le {κ Q : ℝ} {ρ : ℂ} (h : ρ ∈ region (κ / 8) Q) :
    1 - ρ.re ≤ κ / ell Q ρ.im / 8 := by
  simp only [region, mem_ofPred_eq] at h
  rw [div_right_comm] at h
  linarith

theorem one_div_add_ge {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (h : u ≤ x / 8) :
    8 / 9 * (1 / x) ≤ 1 / (x + u) := by
  rw [mul_one_div, div_le_div_iff₀ hx (by linarith)]
  linarith

private theorem exists_off_axis {θ : ℝ} (A D : ℝ) (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → C * κ ≤ 1 / 200 →
      κ / 8 < (1 - (θ + 1) / 2) * Real.log 2 →
      ∀ (Q : ℝ) (δ₀ δ₁ δ₂ : ℕ) (E₀ E₁ E₂ : ℂ → ℂ) (b₀ b₁ b₂ : ℕ → ℂ),
      IsLFunction θ A D Q δ₀ E₀ b₀ → IsLFunction θ A D Q δ₁ E₁ b₁ → IsLFunction θ A D Q δ₂ E₂ b₂ →
      (∀ (n : ℕ) (t : ℝ),
        0 ≤ (3 * b₀ n + 4 * b₁ n * (n : ℂ) ^ (-(t * I)) + b₂ n * (n : ℂ) ^ (-(2 * t * I))).re) →
      ∀ ρ ∈ region (κ / 8) Q, E₁ ρ = 0 →
        ¬(δ₁ = 0 ∧ δ₂ = 0) ∧ |ρ.im| ≤ 5 * (κ / ell Q ρ.im) := by
  obtain ⟨C, hC, H⟩ := exists_three_four_one_ineq A D hθ
  refine ⟨C, hC, fun κ hκ hκ1 hκ2 hκ3 Q δ₀ δ₁ δ₂ E₀ E₁ E₂ b₀ b₁ b₂ h₀ h₁ h₂ hpos ρ hρ h0 => ?_⟩
  obtain ⟨hx, hx1, hCx⟩ := scale_facts hκ hκ1 hκ2 (half_le_ell h₀.one_le ρ.im)
  have hu := one_sub_re_le hρ
  have hβ := h₁.re_le_one h0
  have a := H Q δ₀ δ₁ δ₂ E₀ E₁ E₂ b₀ b₁ b₂ h₀ h₁ h₂ hpos ρ
    (lt_re_of_mem_region (by linarith) hκ3 h₀.one_le hρ).le h0 _ hx (by linarith)
  generalize κ / ell Q ρ.im = x at *
  have e := one_div_add_ge hx (by linarith) hu
  have hx' : 0 < 1 / x := by positivity
  rw [div_eq_mul_one_div 4, div_eq_mul_one_div 3] at a
  constructor
  · rintro ⟨rfl, rfl⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at a
    linarith
  · by_contra hh
    have hγ : (5 * x) ^ 2 ≤ ρ.im ^ 2 := by
      rw [← sq_abs ρ.im]
      gcongr
      exact (not_le.1 hh).le
    have d1 : (δ₁ : ℝ) ≤ 1 := by exact_mod_cast h₁.delta_le
    have d2 : (δ₂ : ℝ) ≤ 1 := by exact_mod_cast h₂.delta_le
    have f1 : x / (x ^ 2 + ρ.im ^ 2) ≤ 1 / 26 * (1 / x) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hx]
      nlinarith
    have f2 : x / (x ^ 2 + (2 * ρ.im) ^ 2) ≤ 1 / 26 * (1 / x) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hx]
      nlinarith
    have g1 : δ₁ * (x / (x ^ 2 + ρ.im ^ 2)) ≤ 1 * (1 / 26 * (1 / x)) := by gcongr
    have g2 : δ₂ * (x / (x ^ 2 + (2 * ρ.im) ^ 2)) ≤ 1 * (1 / 26 * (1 / x)) := by gcongr
    linarith

theorem exists_zeroFree_of_three_four_one {θ : ℝ} (A D : ℝ) (hθ : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ c < (1 - θ) * Real.log 2 ∧
      ∀ (Q : ℝ) (δ₀ : ℕ) (E₀ E₁ E₂ : ℂ → ℂ) (b₀ b₁ b₂ : ℕ → ℂ),
      IsLFunction θ A D Q δ₀ E₀ b₀ → IsLFunction θ A D Q 0 E₁ b₁ → IsLFunction θ A D Q 0 E₂ b₂ →
      (∀ (n : ℕ) (t : ℝ),
        0 ≤ (3 * b₀ n + 4 * b₁ n * (n : ℂ) ^ (-(t * I)) + b₂ n * (n : ℂ) ^ (-(2 * t * I))).re) →
      ZeroFree c Q E₁ := by
  obtain ⟨C, hC, H⟩ := exists_off_axis A D hθ
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := exists_kappa hθ hC
  exact ⟨κ / 8, by linarith, k5, fun Q δ₀ E₀ E₁ E₂ b₀ b₁ b₂ h₀ h₁ h₂ hpos ρ hρ h0 =>
    (H κ k1 k2 k3 k4 Q δ₀ 0 0 E₀ E₁ E₂ b₀ b₁ b₂ h₀ h₁ h₂ hpos ρ hρ h0).1 ⟨rfl, rfl⟩⟩

private theorem three_four_one_of_real {b₀ b₁ : ℂ} (h₀ : b₀.im = 0) (h₁ : b₁.im = 0)
    (h : ‖b₁‖ ≤ b₀.re) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    0 ≤ (3 * b₀ + 4 * b₁ * (n : ℂ) ^ (-(t * I)) + b₀ * (n : ℂ) ^ (-(2 * t * I))).re := by
  have e : (n : ℂ) ^ (-(2 * t * I)) = ((n : ℂ) ^ (-(t * I))) ^ 2 := by
    rw [← cpow_nat_mul]
    congr 1
    push_cast
    ring
  have e1 : ‖(n : ℂ) ^ (-(t * I))‖ = 1 := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  rw [e]
  generalize (n : ℂ) ^ (-(t * I)) = w at *
  have e2 : w.re * w.re + w.im * w.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, e1]; norm_num
  have e3 := abs_le.1 ((abs_re_le_norm b₁).trans h)
  simp only [add_re, mul_re, re_ofNat, im_ofNat, h₀, h₁, mul_im, sq, zero_mul, mul_zero,
    sub_zero, add_zero]
  have e4 : w.re * w.re - w.im * w.im = 2 * (w.re * w.re) - 1 := by linarith
  rw [e4]
  have p1 := mul_nonneg (by linarith : 0 ≤ b₀.re + b₁.re) (sq_nonneg (w.re + 1))
  have p2 := mul_nonneg (by linarith : 0 ≤ b₀.re - b₁.re) (sq_nonneg (w.re - 1))
  nlinarith

private theorem re_one_div_ge {y u γ : ℝ} (hy : 0 < y) (hu : 0 ≤ u) (hu' : u ≤ y / 8) (hγ : |γ| ≤ 5 * y) :
    0.98 * (1 / (50 * y)) ≤ (50 * y + u) / ((50 * y + u) ^ 2 + γ ^ 2) := by
  have h1 : γ ^ 2 ≤ (5 * y) ^ 2 := by
    rw [← sq_abs γ]; gcongr
  have h2 : (50 * y + u) ^ 2 ≤ (50 * y + y / 8) ^ 2 := by gcongr
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hu hy.le, mul_pos hy hy]

theorem re_one_div_real (x : ℝ) : (1 / (((1 + x : ℝ) : ℂ) - 1)).re = 1 / x := by
  have : ((1 + x : ℝ) : ℂ) - 1 = (x : ℂ) := by push_cast; ring
  rw [this, ← ofReal_one, ← ofReal_div, ofReal_re]

private theorem exists_sum_order_lt_two {θ : ℝ} (A D : ℝ) (hθ : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ c < (1 - θ) * Real.log 2 ∧
      ∀ (Q : ℝ) (δ₀ δ₁ : ℕ) (E₀ E₁ : ℂ → ℂ) (b₀ b₁ : ℕ → ℂ),
      IsLFunction θ A D Q δ₀ E₀ b₀ → IsLFunction θ A D Q δ₁ E₁ b₁ →
      (∀ n, (b₀ n).im = 0) → (∀ n, (b₁ n).im = 0) → (∀ n, ‖b₁ n‖ ≤ (b₀ n).re) →
      (δ₁ = 0 ∨ ∀ n, 0 ≤ (b₁ n).re) →
      ∀ T : Finset ℂ, (∀ ρ ∈ T, ρ ∈ region c Q ∧ E₁ ρ = 0) →
        ∑ ρ ∈ T, analyticOrderNatAt E₁ ρ < 2 := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_off_axis A D hθ
  obtain ⟨C₂, hC₂, H₂⟩ := exists_re_LSeries_le A D hθ
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := exists_kappa hθ (add_pos hC₁ hC₂)
  have k6 : C₁ * κ ≤ 1 / 200 := by nlinarith
  have k7 : C₂ * κ ≤ 1 / 200 := by nlinarith
  refine ⟨κ / 8, by linarith, k5, fun Q δ₀ δ₁ E₀ E₁ b₀ b₁ h₀ h₁ i₀ i₁ hb hδ T hT => ?_⟩
  have hQ := h₀.one_le
  obtain ⟨hy, hy1, hCy⟩ := scale_facts k1 k2 k7 (half_le_ell hQ 0)
  have hxy : ∀ t, κ / ell Q t ≤ κ / ell Q 0 := fun t => by
    have := ell_pos hQ 0
    gcongr
    exact ell_zero_le hQ t
  have hpos : ∀ (n : ℕ) (t : ℝ),
      0 ≤ (3 * b₀ n + 4 * b₁ n * (n : ℂ) ^ (-(t * I)) + b₀ n * (n : ℂ) ^ (-(2 * t * I))).re := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn
    · have e0 := h₀.coeff 0
      have e1 := h₁.coeff 0
      simp at e0 e1
      simp [e0, e1]
    · exact three_four_one_of_real (i₀ n) (i₁ n) (hb n) hn t
  have hT' : ∀ ρ ∈ T, |ρ.im| ≤ 5 * (κ / ell Q 0) ∧ 1 - ρ.re ≤ κ / ell Q 0 / 8 := fun ρ hρ => by
    have := (H₁ κ k1 k2 k6 k4 Q δ₀ δ₁ δ₀ E₀ E₁ E₀ b₀ b₁ b₀ h₀ h₁ h₀ hpos ρ (hT ρ hρ).1
      (hT ρ hρ).2).2
    have := one_sub_re_le (hT ρ hρ).1
    have := hxy ρ.im
    constructor <;> linarith
  generalize κ / ell Q 0 = y at *
  have hσ : 1 < 1 + 50 * y := by linarith
  have a0 := H₂ Q δ₀ E₀ b₀ h₀ (1 + 50 * y : ℝ) (by simpa) (by simp; linarith) ∅ (by simp)
  have a1 := H₂ Q δ₁ E₁ b₁ h₁ (1 + 50 * y : ℝ) (by simpa) (by simp; linarith) T fun ρ hρ =>
    ⟨(lt_re_of_mem_region (by linarith) k4 hQ (hT ρ hρ).1).le, by
      rw [ofReal_im, sub_zero]; linarith [(hT' ρ hρ).1], (hT ρ hρ).2⟩
  rw [re_one_div_real, ofReal_im] at a0 a1
  have e1 : (∑ ρ ∈ T, (analyticOrderNatAt E₁ ρ : ℝ)) * (0.98 * (1 / (50 * y)))
      ≤ ∑ ρ ∈ T, (analyticOrderNatAt E₁ ρ : ℝ) * (1 / (((1 + 50 * y : ℝ) : ℂ) - ρ)).re := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((1 + 50 * y : ℝ) : ℂ) - ρ = ((50 * y + (1 - ρ.re) : ℝ) : ℂ) + (-ρ.im : ℝ) * I := by
      apply Complex.ext <;> simp
      ring
    rw [this, re_one_div_eq]
    exact re_one_div_ge hy (by linarith [h₁.re_le_one (hT ρ hρ).2]) (hT' ρ hρ).2
      (by rw [abs_neg]; exact (hT' ρ hρ).1)
  by_contra hh
  have e2 : (2 : ℝ) ≤ ∑ ρ ∈ T, (analyticOrderNatAt E₁ ρ : ℝ) := by exact_mod_cast not_lt.1 hh
  have hz : 0 < 1 / (50 * y) := by positivity
  have e3 : 2 * (0.98 * (1 / (50 * y)))
      ≤ (∑ ρ ∈ T, (analyticOrderNatAt E₁ ρ : ℝ)) * (0.98 * (1 / (50 * y))) := by gcongr
  have e4 : 1 / y = 50 * (1 / (50 * y)) := by field_simp
  have d0 : δ₀ * (1 / (50 * y)) ≤ 1 / (50 * y) :=
    mul_le_of_le_one_left hz.le (by exact_mod_cast h₀.delta_le)
  have d1 : δ₁ * (1 / (50 * y)) ≤ 1 / (50 * y) :=
    mul_le_of_le_one_left hz.le (by exact_mod_cast h₁.delta_le)
  rw [Finset.sum_empty] at a0
  rcases hδ with rfl | hδ
  · have p := re_nonneg_of_hasSum (σ := 1 + 50 * y) (f := fun n => b₀ n + b₁ n)
      (HasSum.congr_fun ((h₀.hasSum_real hσ).add (h₁.hasSum_real hσ)) fun n => by ring)
      fun n => by
        have := abs_le.1 ((abs_re_le_norm _).trans (hb n))
        rw [add_re]; linarith
    rw [add_re] at p
    simp only [Nat.cast_zero, zero_mul] at a1
    linarith
  · have p := re_nonneg_of_hasSum (h₁.hasSum_real hσ) hδ
    linarith

theorem exists_zeroFree_or_exceptional {θ : ℝ} (A D : ℝ) (hθ : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ c < (1 - θ) * Real.log 2 ∧
      ∀ (Q : ℝ) (δ₀ δ₁ : ℕ) (E₀ E₁ : ℂ → ℂ) (b₀ b₁ : ℕ → ℂ),
      IsLFunction θ A D Q δ₀ E₀ b₀ → IsLFunction θ A D Q δ₁ E₁ b₁ →
      (∀ n, (b₀ n).im = 0) → (∀ n, (b₁ n).im = 0) → (∀ n, ‖b₁ n‖ ≤ (b₀ n).re) →
      (δ₁ = 0 ∨ ∀ n, 0 ≤ (b₁ n).re) →
      ZeroFree c Q E₁ ∨ ∃ β : ℝ, β ≤ 1 ∧ ExceptionalZero c Q E₁ β := by
  classical
  obtain ⟨c, hc, hc', H⟩ := exists_sum_order_lt_two A D hθ
  refine ⟨c, hc, hc', fun Q δ₀ δ₁ E₀ E₁ b₀ b₁ h₀ h₁ i₀ i₁ hb hδ => ?_⟩
  have H := H Q δ₀ δ₁ E₀ E₁ b₀ b₁ h₀ h₁ i₀ i₁ hb hδ
  have hre : ∀ s ∈ region c Q, θ < s.re := fun s hs => lt_re_of_mem_region hc.le hc' h₀.one_le hs
  have huniq : ∀ ρ ∈ region c Q, E₁ ρ = 0 → ∀ s ∈ region c Q, E₁ s = 0 → s = ρ := by
    intro ρ hρ h0 s hs h0'
    by_contra hne
    have := H {s, ρ} (by simp [*])
    rw [Finset.sum_pair hne] at this
    have := h₁.one_le_order hθ (hre _ hρ) h0
    have := h₁.one_le_order hθ (hre _ hs) h0'
    omega
  by_cases hz : ZeroFree c Q E₁
  · exact Or.inl hz
  right
  simp only [ZeroFree, not_forall, not_not] at hz
  obtain ⟨ρ, hρ, h0⟩ := hz
  have h1 : starRingEnd ℂ ρ = ρ := huniq ρ hρ h0 _ (by simpa [region, ell] using hρ)
    (by rw [h₁.conj hθ i₁ (hre _ hρ), h0, map_zero])
  obtain ⟨β, rfl⟩ := conj_eq_iff_real.1 h1
  refine ⟨β, by simpa using h₁.re_le_one h0, hρ, h0, fun hd => ?_, huniq _ hρ h0⟩
  have h2 := H {(β : ℂ)} (by simp [*])
  rw [Finset.sum_singleton] at h2
  have h3 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2)
    (h₁.analytic _ (hre _ hρ))).2 (fun i hi => by interval_cases i <;> simp [*])
  rw [← Nat.cast_analyticOrderNatAt (h₁.analyticOrderAt_ne_top hθ (hre _ hρ))] at h3
  have : 2 ≤ analyticOrderNatAt E₁ β := by exact_mod_cast h3
  omega

theorem exists_landau_repulsion {θ : ℝ} (A D : ℝ) (hθ : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ c < (1 - θ) * Real.log 2 ∧
      ∀ (Q : ℝ) (δ₀ : ℕ) (E₀ E₁ E₂ E₃ : ℂ → ℂ) (b₀ b₁ b₂ b₃ : ℕ → ℂ),
      IsLFunction θ A D Q δ₀ E₀ b₀ → IsLFunction θ A D Q 0 E₁ b₁ → IsLFunction θ A D Q 0 E₂ b₂ →
      IsLFunction θ A D Q 0 E₃ b₃ → (∀ n, 0 ≤ (b₀ n + b₁ n + b₂ n + b₃ n).re) →
      ∀ β₁ β₂ : ℝ, E₁ β₁ = 0 → E₂ β₂ = 0 → (β₁ : ℂ) ∈ region c Q → (β₂ : ℂ) ∉ region c Q := by
  obtain ⟨C, hC, H⟩ := exists_re_LSeries_le A D hθ
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := exists_kappa hθ hC
  refine ⟨κ / 8, by linarith, k5,
    fun Q δ₀ E₀ E₁ E₂ E₃ b₀ b₁ b₂ b₃ h₀ h₁ h₂ h₃ hpos β₁ β₂ z₁ z₂ r₁ r₂ => ?_⟩
  have hQ := h₀.one_le
  obtain ⟨hx, hx1, hCx⟩ := scale_facts k1 k2 k3 (half_le_ell hQ 0)
  have u₁ := one_sub_re_le r₁
  have u₂ := one_sub_re_le r₂
  rw [ofReal_im] at u₁ u₂
  generalize κ / ell Q 0 = x at *
  have hσ : 1 < 1 + x := by linarith
  have key : ∀ (E : ℂ → ℂ) (b : ℕ → ℂ) (β : ℝ), IsLFunction θ A D Q 0 E b → E β = 0 →
      (β : ℂ) ∈ region (κ / 8) Q → 1 - (β : ℂ).re ≤ x / 8 →
      (LSeries b (1 + x : ℝ)).re ≤ -(8 / 9 * (1 / x)) + C * ell Q 0 := by
    intro E b β h z r u
    have hre := lt_re_of_mem_region (by linarith) k4 hQ r
    have a := H Q 0 E b h (1 + x : ℝ) (by simpa) (by simp; linarith) {(β : ℂ)}
      (by simpa using ⟨hre.le, z⟩)
    have hβ := h.re_le_one z
    have hm : (1 : ℝ) ≤ analyticOrderNatAt E β := by
      exact_mod_cast h.one_le_order hθ (by linarith) z
    have e : (1 / (((1 + x : ℝ) : ℂ) - β)).re = 1 / (x + (1 - (β : ℂ).re)) := by
      rw [← ofReal_sub, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_re]
      congr 1
      ring
    rw [Finset.sum_singleton, e, ofReal_im] at a
    have e1 := one_div_add_ge hx (by linarith) u
    have e2 : 1 / (x + (1 - (β : ℂ).re)) ≤ analyticOrderNatAt E β * (1 / (x + (1 - (β : ℂ).re))) :=
      le_mul_of_one_le_left (one_div_nonneg.2 (by linarith)) hm
    simp only [Nat.cast_zero, zero_mul] at a
    linarith
  have a0 := H Q δ₀ E₀ b₀ h₀ (1 + x : ℝ) (by simpa) (by simp; linarith) ∅ (by simp)
  have a3 := H Q 0 E₃ b₃ h₃ (1 + x : ℝ) (by simpa) (by simp; linarith) ∅ (by simp)
  have a1 := key E₁ b₁ β₁ h₁ z₁ r₁ u₁
  have a2 := key E₂ b₂ β₂ h₂ z₂ r₂ u₂
  rw [re_one_div_real, ofReal_im, Finset.sum_empty] at a0 a3
  have p := re_nonneg_of_hasSum (σ := 1 + x) (f := fun n => b₀ n + b₁ n + b₂ n + b₃ n)
    (HasSum.congr_fun ((((h₀.hasSum_real hσ).add (h₁.hasSum_real hσ)).add
      (h₂.hasSum_real hσ)).add (h₃.hasSum_real hσ)) fun n => by ring) hpos
  have hz : 0 < 1 / x := by positivity
  have d0 : δ₀ * (1 / x) ≤ 1 / x := mul_le_of_le_one_left hz.le (by exact_mod_cast h₀.delta_le)
  simp only [add_re, Nat.cast_zero, zero_mul] at p a3
  linarith

end Science.ZeroFreeRegion
