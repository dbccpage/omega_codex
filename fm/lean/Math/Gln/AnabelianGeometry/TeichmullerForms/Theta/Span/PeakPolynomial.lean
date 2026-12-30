import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Finset ComplexConjugate
open scoped InnerProductSpace

theorem exists_abel_mean {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) : ∃ (m : ℕ) (c : ℕ → ℝ), 2 ≤ ∑ j ∈ range m, c j ∧
    ∀ z b : ℂ, ‖z‖ ≤ 1 → ‖b‖ ≤ 2 → ‖b - 1‖ ≤ L * ‖z - 1‖ → -ε ≤ (b * ∑ j ∈ range m, c j * z ^ j).re := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min one_half_pos (by positivity : 0 < ε / 16 / L))
  obtain ⟨hδ₁, hδ₂⟩ := lt_min_iff.1 hδ'
  rw [lt_div_iff₀ hL] at hδ₂
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_min one_half_pos (by positivity : 0 < ε / 16)) (sub_lt_self 1 hδ)
  obtain ⟨hm₁, hm₂⟩ := lt_min_iff.1 hm
  refine ⟨m, fun j => 4 * δ * (1 - δ) ^ j, ?_, fun z b hz hb hbz => ?_⟩
  · rw [← mul_sum]; linarith [mul_neg_geom_sum (1 - δ) m]
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = (1 - δ : ℝ) * z := ⟨_, rfl⟩
  have hy₁ : ‖y‖ ≤ 1 - δ := by
    rw [hy, norm_mul, Complex.norm_of_nonneg (by linarith)]; nlinarith
  have hre : δ ≤ (1 - y).re := by rw [Complex.sub_re, Complex.one_re]; linarith [y.re_le_norm]
  have hn := hre.trans (Complex.re_le_norm _)
  have hpos := hδ.trans_le hn
  have hz₁ : ‖z - 1‖ ≤ 2 * ‖1 - y‖ := by
    rw [show z - 1 = δ * z - (1 - y) by rw [hy]; push_cast; ring]
    grw [norm_sub_le, norm_mul, Complex.norm_of_nonneg hδ.le, hz]; linarith
  have e : b * ∑ j ∈ range m, (4 * δ * (1 - δ) ^ j : ℝ) * z ^ j =
      (4 * δ : ℝ) * (1 - y)⁻¹ - (4 * δ : ℝ) * (b * y ^ m - (b - 1)) / (1 - y) := by
    have := norm_pos_iff.1 hpos
    simp only [Complex.ofReal_mul (4 * δ), Complex.ofReal_pow, mul_assoc ((4 * δ : ℝ) : ℂ), ← mul_pow, ← hy, ← mul_sum]
    rw [eq_div_of_mul_eq this (geom_sum_mul_neg y m)]; ring
  have h₁ : 0 ≤ 4 * δ * (1 - y)⁻¹.re := by
    rw [Complex.inv_re]; exact mul_nonneg (by positivity) (div_nonneg (by linarith) (Complex.normSq_nonneg _))
  have h₂ : ‖(4 * δ : ℝ) * (b * y ^ m - (b - 1)) / (1 - y)‖ ≤ ε := by
    rw [norm_div, div_le_iff₀ hpos, norm_mul, Complex.norm_of_nonneg (by positivity)]
    grw [norm_sub_le (b * y ^ m), norm_mul, norm_pow, hb, hy₁, hm₂, hbz, hz₁]
    nlinarith
  rw [e, Complex.sub_re, Complex.re_ofReal_mul]
  linarith [(Complex.re_le_norm _).trans h₂]

theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) : ‖z ^ r - 1‖ ≤ r * ‖z - 1‖ := by
  grw [← geom_sum_mul, norm_mul, norm_sum_le]; simp [hz]

theorem exists_order_bound (r : ℕ) (C : ℝ) : ∃ N > 0, ∃ η > 0, ∀ (G E : Type) [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : G → E), (∀ g, ‖u g‖ = 1) →
    (∀ g h, ⟪u h, u (g * h)⟫_ℂ = ⟪u 1, u g⟫_ℂ) → ∑ g, ‖⟪u 1, u g⟫_ℂ‖ ^ r ≤ C →
      ∀ g, ‖⟪u 1, u g⟫_ℂ - 1‖ ≤ η → g ^ N = 1 := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (C / 2⁻¹ ^ r)
  refine ⟨M.factorial, M.factorial_pos, ((M : ℝ) + 1)⁻¹ ^ 2 / 2, by positivity, fun G E _ _ _ _ u hu hinv hC g hg => ?_⟩
  have hsq (a b) : dist (u a) (u b) ^ 2 = 2 - 2 * (⟪u a, u b⟫_ℂ).re := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hu, hu, RCLike.re_to_complex]; ring
  have step (j : ℕ) : dist (u (g ^ j)) (u (g ^ (j + 1))) ≤ ((M : ℝ) + 1)⁻¹ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hg)).1
    rw [Complex.sub_re, Complex.one_re] at this
    rw [hsq, pow_succ' g, hinv]; linarith
  have big (j) (hj : j ∈ range M) : 2⁻¹ ^ r ≤ ‖⟪u 1, u (g ^ j)⟫_ℂ‖ ^ r := by
    have h₁ := dist_le_range_sum_of_dist_le (f := fun j => u (g ^ j)) j fun {k} _ => step k
    simp only [pow_zero, sum_const, card_range, nsmul_eq_mul] at h₁
    have h₂ := pow_le_one₀ (n := 2) dist_nonneg (h₁.trans (mul_inv_le_one_of_le₀
      (mod_cast (mem_range.1 hj).le.trans M.le_succ) (by positivity)))
    gcongr
    linarith [hsq 1 (g ^ j), Complex.re_le_norm ⟪u 1, u (g ^ j)⟫_ℂ]
  refine orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial (orderOf_pos g) (not_lt.1 fun hlt => hM.not_ge ?_))
  have := card_nsmul_le_sum _ _ _ big
  rw [card_range, nsmul_eq_mul, ← sum_image (f := fun g => ‖⟪u 1, u g⟫_ℂ‖ ^ r)
    (pow_injOn_Iio_orderOf.mono fun j hj => (mem_range.1 hj).trans hlt)] at this
  exact (le_div_iff₀ (by positivity)).2 (this.trans ((sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hC))

theorem exists_peak_polynomial (r : ℕ) {C : ℝ} (hC : 0 < C) : ∃ N > 0, ∃ (m : ℕ) (c : ℕ → ℝ),
    ∀ (G E : Type) [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : G → E),
      (∀ g, ‖u g‖ = 1) → (∀ g h, ⟪u h, u (g * h)⟫_ℂ = ⟪u 1, u g⟫_ℂ) → ∑ g, ‖⟪u 1, u g⟫_ℂ‖ ^ r ≤ C →
      ∀ a : G → ℂ, (∀ g, ‖a g‖ ≤ 2) → (∀ g, g ^ N = 1 → a g = 1) →
        1 ≤ (∑ g, a g * conj (⟪u 1, u g⟫_ℂ ^ r * ∑ j ∈ range m, c j * ⟪u 1, u g⟫_ℂ ^ j)).re := by
  obtain ⟨N, hN, η, hη, horder⟩ := exists_order_bound r C
  obtain ⟨m, c, hc, habel⟩ := exists_abel_mean (L := 2 * r + 3 / η) (by positivity) (inv_pos.2 hC)
  refine ⟨N, hN, m, c, fun G E _ _ _ _ u hu hinv hsum a ha ha₁ => ?_⟩
  have term (g) : 0 ≤ (a g * conj (⟪u 1, u g⟫_ℂ ^ r * ∑ j ∈ range m, c j * ⟪u 1, u g⟫_ℂ ^ j)).re +
      ‖⟪u 1, u g⟫_ℂ‖ ^ r * C⁻¹ := by
    have hz : ‖⟪u 1, u g⟫_ℂ‖ ≤ 1 := by simpa [hu] using norm_inner_le_norm (𝕜 := ℂ) (u 1) (u g)
    have hnear := fun h => ha₁ g (horder G E u hu hinv hsum g h)
    generalize ⟪u 1, u g⟫_ℂ = z at hz hnear
    obtain ⟨ω, hω, e⟩ := Complex.exists_norm_mul_eq_self z
    have hb : ‖conj (a g) * ω ^ r‖ ≤ 2 := by simpa [hω] using ha g
    have := habel z _ hz hb <| by
      rw [add_mul]
      rcases le_total ‖z - 1‖ η with h | h
      · have : ‖ω - z‖ ≤ ‖z - 1‖ := by
          rw [show ω - z = ω * (‖(1 : ℂ)‖ - ‖z‖ : ℝ) by simp [mul_sub, e], norm_mul, hω, one_mul,
            Complex.norm_real, norm_sub_rev z]
          exact abs_norm_sub_norm_le _ _
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        grw [hnear h, map_one, one_mul, norm_pow_sub_one_le hω, norm_sub_le_norm_sub_add_norm_sub ω z 1, this]
        linarith
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        grw [← h, div_mul_cancel₀ _ hη.ne', norm_sub_le, hb]; norm_num
    have e' : conj (a g) * z ^ r = (‖z‖ ^ r : ℝ) * (conj (a g) * ω ^ r) := by
      conv_lhs => rw [← e]
      push_cast; ring
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, ← mul_assoc, e', mul_assoc, Complex.re_ofReal_mul, ← mul_add]
    exact mul_nonneg (by positivity) (by linarith)
  have h₁ := single_le_sum (fun g _ => term g) (mem_univ 1)
  have e : ⟪u 1, u 1⟫_ℂ = 1 := by simp [hu]
  rw [sum_add_distrib, ← sum_mul, ← Complex.re_sum] at h₁
  simp only [e, ha₁ 1 (one_pow _), one_pow, one_mul, mul_one, Complex.conj_re, norm_one, ← Complex.ofReal_sum,
    Complex.ofReal_re] at h₁
  linarith [mul_inv_le_one_of_le₀ hsum hC.le, inv_pos.2 hC]

end MainClauses.AnabelianReciprocity.Forms.Theta.Span
