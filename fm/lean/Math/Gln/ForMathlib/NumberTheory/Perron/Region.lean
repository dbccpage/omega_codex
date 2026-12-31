import Gln.ForMathlib.NumberTheory.Perron.Explicit
import Gln.ForMathlib.NumberTheory.Perron.Growth
import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Basic

open Finset Complex

namespace Science.Perron

lemma log_conductor_le {Q K u t : ℝ} (hQ : 1 ≤ Q) (hu : 4 / 5 ≤ u) (hK : Real.log Q ≤ K * u)
    (ht : |t| ≤ Real.exp u) : Real.log (Q * (|t| + 2)) ≤ (|K| + 4) * u := by
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp (by linarith)
  have h2 : Real.log (|t| + 2) ≤ Real.log (3 * Real.exp u) := Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h2
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (x := 3) (by norm_num)]
  rw [Real.log_mul (by linarith) (by positivity)]
  nlinarith [le_abs_self K]

lemma norm_sum_pole_le {ι : Type*} {S : Finset ι} {r ρ : ι → ℂ} {y : ℝ}
    (hρ : ∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1) (hy : 1 ≤ y) :
    ‖∑ j ∈ S, r j * (y : ℂ) ^ ρ j / ρ j‖ ≤ 2 * y * ∑ j ∈ S, ‖r j‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have h1 : 1 / 2 ≤ ‖ρ j‖ := (hρ j hj).1.trans (re_le_norm _)
  have h2 : y ^ (ρ j).re ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (hρ j hj).2
  rw [Real.rpow_one] at h2
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith), div_le_iff₀ (by linarith)]
  calc _ ≤ ‖r j‖ * y := by gcongr
    _ = 2 * y * ‖r j‖ * (1 / 2) := by ring
    _ ≤ _ := by gcongr

private lemma norm_sum_sub_le_of_lt_two {ι : Type*} {S : Finset ι} {r ρ : ι → ℂ} {b : ℕ → ℂ} {D y : ℝ}
    (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n)) (hρ : ∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1)
    (hy : 1 ≤ y) (hy2 : y < 2) :
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, b n - ∑ j ∈ S, r j * (y : ℂ) ^ ρ j / ρ j‖ ≤ D + 4 * ∑ j ∈ S, ‖r j‖ := by
  have e : ⌊y⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).2 ⟨by simpa using hy, by norm_num; exact hy2⟩
  rw [e, Icc_self, sum_singleton]
  refine (norm_sub_le _ _).trans (add_le_add (by simpa using hb 1 le_rfl) ((norm_sum_pole_le hρ hy).trans ?_))
  exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_sum_sub_le_of_region (c K : ℝ) (k : ℕ) (hc : 0 < c) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ {ι : Type} (S : Finset ι) (r ρ : ι → ℂ) (b : ℕ → ℂ) (G : ℂ → ℂ)
      (D B Q : ℝ), 1 ≤ Q → 0 ≤ B → (∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n)) →
      (∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1) →
      DifferentiableOn ℂ G {s | 1 - c / Real.log (Q * (|s.im| + 2)) ≤ s.re ∧ s.re ≤ 2} →
      (∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) ≤ s.re → s.re ≤ 2 →
        ‖G s‖ ≤ B * Real.log (Q * (|s.im| + 2)) ^ k) →
      (∀ s : ℂ, 1 < s.re → s.re ≤ 2 → G s = LSeries b s - ∑ j ∈ S, r j / (s - ρ j)) →
      ∀ x y : ℝ, 2 ≤ x → Real.log Q ≤ K * √(Real.log x) → 1 ≤ y → y ≤ x →
        ‖∑ n ∈ Icc 1 ⌊y⌋₊, b n - ∑ j ∈ S, r j * (y : ℂ) ^ ρ j / ρ j‖ ≤
          C * (D + B + ∑ j ∈ S, ‖r j‖) * x * Real.exp (-c' * √(Real.log x)) := by
  set K' := |K| + 4 with hK'
  have hK4 : 4 ≤ K' := by linarith [abs_nonneg K]
  set c₁ := min c 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_min hc one_pos
  have hc₁1 : c₁ ≤ 1 := min_le_right _ _
  have hc₁c : c₁ ≤ c := min_le_left _ _
  set c₂ := c₁ / (2 * K') with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  have hc₂1 : c₂ ≤ 1 / 2 := by rw [hc₂, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨C, hC, hCu⟩ := exists_pow_mul_exp_le (k + 4) hc₂0
  refine ⟨c₂ / 2, 2 * 10 ^ 5 * K' ^ k * C + 4, by positivity, by positivity, ?_⟩
  intro ι S r ρ b G D B Q hQ hB0 hb hρ hG hB hGb x y hx hQK hy hyx
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hb 1 le_rfl)
  set R := ∑ j ∈ S, ‖r j‖ with hR
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  have hx0 : 0 < x := by linarith
  have hu := le_sqrt_log hx
  rcases lt_or_ge y 2 with hy2 | hy2
  · refine (norm_sum_sub_le_of_lt_two hb hρ hy hy2).trans ?_
    have h1 := one_le_mul_exp (c := c₂ / 2) (by linarith) hx
    have h2 : 0 ≤ 2 * 10 ^ 5 * K' ^ k * C := by positivity
    rw [← hR, mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
    nlinarith
  have hL : √(Real.log x) ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg (by linarith))
  set u := √(Real.log x) with hudef
  have hKu : 3 ≤ K' * u := by nlinarith
  set η := c₁ / (K' * u) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by rw [hη, div_le_iff₀ (by positivity)]; linarith
  have hmem : ∀ s ∈ Set.Icc (1 - η) 2 ×ℂ Set.Icc (-Real.exp u) (Real.exp u),
      1 - c / Real.log (Q * (|s.im| + 2)) ≤ s.re ∧ s.re ≤ 2 := fun s hs => by
    refine ⟨le_trans ?_ hs.1.1, hs.1.2⟩
    have h1 := log_conductor_le hQ hu hQK (abs_le.2 hs.2)
    have h2 : 0 < Real.log (Q * (|s.im| + 2)) := ZeroFreeRegion.ell_pos hQ s.im
    rw [hη]; gcongr
  have key := norm_sum_sub_le_of_rect (r := r) (B := B * (K' * u) ^ k) hb hρ hη0.le hη1
    (Real.one_le_exp (by linarith : 0 ≤ u)) (hG.mono hmem) (fun s hs => (hB s (hmem s hs).1 (hmem s hs).2).trans (by
      have h1 := log_conductor_le hQ hu hQK (abs_le.2 hs.2)
      have h2 : 0 < Real.log (Q * (|s.im| + 2)) := ZeroFreeRegion.ell_pos hQ s.im
      gcongr)) (fun s h1 h2 _ => hGb s h1 h2) hy2
  refine key.trans ?_
  have hy0 : 0 < y := by linarith
  have a1 : y * y ^ (-η / 2) ≤ x * Real.exp (-c₂ * u) := by
    have e : Real.exp (-c₂ * u) = x ^ (-η / 2) := by
      rw [Real.rpow_def_of_pos hx0, ← hL, hη, hc₂]; congr 1; field_simp
    rw [e, ← Real.rpow_one_add' hy0.le (by linarith), ← Real.rpow_one_add' hx0.le (by linarith)]
    exact Real.rpow_le_rpow hy0.le hyx (by linarith)
  have a2 : y * (1 / √(Real.exp u)) ≤ x * Real.exp (-c₂ * u) := by
    rw [← Real.exp_half, one_div, ← Real.exp_neg]
    gcongr; nlinarith
  have a3 : Real.log y ^ 2 ≤ u ^ 4 := by
    have := Real.log_nonneg hy
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hL]
    gcongr
  have a4 : D + B * (K' * u) ^ k + R ≤ (D + B + R) * (K' * u) ^ k := by
    have : 1 ≤ (K' * u) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  have a5 := hCu u (by linarith)
  calc _ = 10 ^ 5 * (D + B * (K' * u) ^ k + R) * Real.log y ^ 2 *
        (y * y ^ (-η / 2) + y * (1 / √(Real.exp u))) := by ring
    _ ≤ 10 ^ 5 * ((D + B + R) * (K' * u) ^ k) * u ^ 4 * (x * Real.exp (-c₂ * u) + x * Real.exp (-c₂ * u)) := by
        gcongr
    _ = 2 * 10 ^ 5 * K' ^ k * (D + B + R) * x * (u ^ (k + 4) * Real.exp (-c₂ * u)) := by
        rw [mul_pow]; ring
    _ ≤ 2 * 10 ^ 5 * K' ^ k * (D + B + R) * x * (C * Real.exp (-(c₂ / 2) * u)) := by gcongr
    _ = 2 * 10 ^ 5 * K' ^ k * C * (D + B + R) * x * Real.exp (-(c₂ / 2) * u) := by ring
    _ ≤ _ := by gcongr; linarith

end Science.Perron
