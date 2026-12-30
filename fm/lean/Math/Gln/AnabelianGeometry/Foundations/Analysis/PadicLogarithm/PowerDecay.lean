import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.IntegerInverseBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_N3_Tsec
variable {K : Type} [NormedCommRing K] [IsUltrametricDist K]

theorem one_add_pow_eq_linear_add_sq_mul (h1 : ‖(1:K)‖ ≤ 1) (y : K) (hy : ‖y‖ ≤ 1) (N : ℕ) :
    ∃ T : K, ‖T‖ ≤ 1 ∧ (1 + y) ^ N = 1 + (N : K) * y + y ^ 2 * T := by
  induction N with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨T, hT, e⟩ := ih
    refine ⟨(N : K) + T * (1 + y), ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have := norm_natCast_mul_le N (1 : K); rw [mul_one] at this; exact this.trans h1
      · refine (norm_mul_le _ _).trans ?_
        have h2 : ‖1 + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hy)
        nlinarith [norm_nonneg T, norm_nonneg (1 + y)]
    · rw [pow_succ, e]; push_cast; ring

variable {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l)
include hp hl

omit hp in
theorem one_add_pow_prime_sub_one_expansion (h1 : ‖(1:K)‖ ≤ 1) (y : K) (hy : ‖y‖ ≤ 1) :
    ∃ T : K, ‖T‖ ≤ 1 ∧ (1 + y) ^ l - 1 = (l : K) * y + y ^ 2 * T ∧
      ‖(1 + y) ^ l - 1‖ ≤ max (‖y‖ / l) (‖y‖ ^ 2) := by
  obtain ⟨T, hT, e⟩ := one_add_pow_eq_linear_add_sq_mul h1 y hy l
  refine ⟨T, hT, by rw [e]; ring, ?_⟩
  rw [e, show 1 + (l : K) * y + y ^ 2 * T - 1 = (l : K) * y + y ^ 2 * T by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hl y).le ?_)
  refine (norm_mul_le _ _).trans ?_
  have : ‖y ^ 2‖ ≤ ‖y‖ ^ 2 := norm_pow_le' _ (by norm_num)
  nlinarith [norm_nonneg (y ^ 2), norm_nonneg T, sq_nonneg ‖y‖]

theorem norm_pow_prime_pow_succ_sub_one_le (h1 : ‖(1:K)‖ ≤ 1) (u : K) (hu : ‖u - 1‖ ≤ 1) (n : ℕ) :
    ‖u ^ l ^ (n + 1) - 1‖ ≤ max (‖u ^ l ^ n - 1‖ / l) (‖u ^ l ^ n - 1‖ ^ 2) ∧ ‖u ^ l ^ n - 1‖ ≤ ‖u - 1‖ := by
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hp.one_lt.le
  induction n with
  | zero =>
    simp only [pow_zero, pow_one, le_refl, and_true]
    obtain ⟨_, _, _, hs⟩ := one_add_pow_prime_sub_one_expansion hl h1 (u - 1) hu
    simpa [pow_one] using hs
  | succ n ih =>
    have hb : ‖u ^ l ^ (n + 1) - 1‖ ≤ ‖u - 1‖ := by
      refine ih.1.trans (max_le ?_ ?_)
      · exact (div_le_self (norm_nonneg _) hl1).trans ih.2
      · have h0 := ih.2
        have : ‖u ^ l ^ n - 1‖ ≤ 1 := h0.trans hu
        nlinarith [norm_nonneg (u ^ l ^ n - 1)]
    refine ⟨?_, hb⟩
    obtain ⟨_, _, _, hs⟩ := one_add_pow_prime_sub_one_expansion hl h1 (u ^ l ^ (n + 1) - 1) (hb.trans hu)
    rw [show 1 + (u ^ l ^ (n + 1) - 1) = u ^ l ^ (n + 1) by ring, ← pow_mul, ← pow_succ] at hs
    exact hs
theorem exists_norm_pow_prime_pow_sub_one_le (h1 : ‖(1:K)‖ ≤ 1) (u : K) (hu : ‖u - 1‖ < 1) :
    ∃ n0 : ℕ, ∀ m : ℕ, ‖u ^ l ^ (n0 + m) - 1‖ ≤ (1 / (l : ℝ)) ^ (m + 1) := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0:ℝ) < l := by linarith
  have hil : 1 / (l : ℝ) < 1 := by rw [div_lt_one hl0]; exact hl1
  have hil0 : 0 < 1 / (l : ℝ) := by positivity
  set q := max (1 / (l : ℝ)) ‖u - 1‖ with hq
  have hq1 : q < 1 := max_lt hil hu
  have hq0 : 0 ≤ q := le_trans hil0.le (le_max_left _ _)
  have hs := norm_pow_prime_pow_succ_sub_one_le hp hl h1 u hu.le
  have hA : ∀ n, ‖u ^ l ^ n - 1‖ ≤ q ^ n * ‖u - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine (hs n).1.trans (max_le ?_ ?_)
      · calc ‖u ^ l ^ n - 1‖ / l = ‖u ^ l ^ n - 1‖ * (1 / l) := by ring
          _ ≤ (q ^ n * ‖u - 1‖) * q := mul_le_mul ih (le_max_left _ _) hil0.le (by positivity)
          _ = q ^ (n + 1) * ‖u - 1‖ := by ring
      · calc ‖u ^ l ^ n - 1‖ ^ 2 = ‖u ^ l ^ n - 1‖ * ‖u ^ l ^ n - 1‖ := by ring
          _ ≤ (q ^ n * ‖u - 1‖) * q := mul_le_mul ih ((hs n).2.trans (le_max_right _ _)) (norm_nonneg _) (by positivity)
          _ = q ^ (n + 1) * ‖u - 1‖ := by ring
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hil0 hq1
  refine ⟨n0, fun m => ?_⟩
  induction m with
  | zero =>
    simp only [add_zero, zero_add, pow_one]
    refine (hA n0).trans ?_
    have : q ^ n0 * ‖u - 1‖ ≤ q ^ n0 := by
      have := pow_nonneg hq0 n0; nlinarith [norm_nonneg (u - 1)]
    linarith
  | succ m ih =>
    have hp1 : (1 / (l : ℝ)) ^ (m + 1) ≤ 1 / l := by
      calc (1 / (l : ℝ)) ^ (m + 1) = (1 / (l : ℝ)) ^ m * (1 / l) := pow_succ _ _
        _ ≤ 1 * (1 / l) := by gcongr; exact pow_le_one₀ hil0.le hil.le
        _ = 1 / l := one_mul _
    rw [show n0 + (m + 1) = (n0 + m) + 1 by ring]
    refine (hs (n0 + m)).1.trans (max_le ?_ ?_)
    · calc ‖u ^ l ^ (n0 + m) - 1‖ / l = ‖u ^ l ^ (n0 + m) - 1‖ * (1 / l) := by ring
        _ ≤ (1 / (l : ℝ)) ^ (m + 1) * (1 / l) := by gcongr
        _ = _ := (pow_succ _ _).symm
    · calc ‖u ^ l ^ (n0 + m) - 1‖ ^ 2 = ‖u ^ l ^ (n0 + m) - 1‖ * ‖u ^ l ^ (n0 + m) - 1‖ := by ring
        _ ≤ (1 / (l : ℝ)) ^ (m + 1) * (1 / l) := mul_le_mul ih (ih.trans hp1) (norm_nonneg _) (by positivity)
        _ = _ := (pow_succ _ _).symm
end LtL_N3_Tsec
end PadicSections.G.LocalCurveModels
