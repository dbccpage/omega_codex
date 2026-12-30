import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.VonMangoldtSums

open Finset Real ArithmeticFunction Chebyshev

namespace MumfordTateTateForms.CharacterModFourSums

lemma sqrt_mul_log_le_linear_of_large (X : ℝ) (hX : (10 : ℝ) ^ 14 ≤ X) :
    14 * (√(2 * X + 3) * Real.log (2 * X + 3)) ≤ (4 / 100) * X := by
  have hy : (0 : ℝ) < 2 * X + 3 := by linarith
  set s := √(√(2 * X + 3)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = √(2 * X + 3) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy2 : √(2 * X + 3) ^ 2 = 2 * X + 3 := Real.sq_sqrt hy.le
  have hs4 : s ^ 4 = 2 * X + 3 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, hy2]
  have hsb : 2801 ≤ s := by
    have h1 : ((2801 : ℝ) ^ 2) ^ 2 ≤ 2 * X + 3 := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (by positivity)] at h3
    exact h3
  have hspos : 0 < s := by linarith
  have hlog : Real.log (2 * X + 3) = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]; push_cast; ring
  have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hspos
  have hZ : √(2 * X + 3) * Real.log (2 * X + 3) ≤ 4 * s ^ 3 := by
    rw [← hs2, hlog]
    have : 0 ≤ s ^ 2 := by positivity
    nlinarith
  have h3 : 3 ≤ s ^ 3 := by nlinarith
  have h4 : 2801 * s ^ 3 ≤ s ^ 4 := by
    have := mul_le_mul_of_nonneg_left hsb (pow_nonneg hs0 3)
    nlinarith
  nlinarith

lemma le_log_mul_card_primesModFourUpTo (X : ℕ) (hX : 10 ^ 14 ≤ X) :
    (X : ℝ) ≤ 60 * Real.log X * (primesModFourUpTo X).card := by
  have hX3 : 3 ≤ X := le_trans (by norm_num) hX
  have hXr : (10 : ℝ) ^ 14 ≤ X := by exact_mod_cast hX
  have hlow := vonMangoldt_chiFour_sum_lower_bound X hX3
  have hup := vonMangoldt_chiFour_sum_upper_bound X hX3
  push_cast at hup
  have p5 := psi_le (x := 2 * X / 5) (by linarith)
  have p11 := psi_le (x := 2 * X / 11) (by linarith)
  have pt := psi_sub_theta_le (x := 2 * X) (by linarith)
  have hy1 : (1 : ℝ) ≤ 2 * X + 3 := by linarith
  have hL0 : 0 ≤ Real.log (2 * X + 3) := Real.log_nonneg hy1
  have mono : ∀ t : ℝ, 1 ≤ t → t ≤ 2 * X + 3 → √t * Real.log t ≤ √(2 * X + 3) * Real.log (2 * X + 3) :=
    fun t h1 h2 => mul_le_mul (Real.sqrt_le_sqrt h2) (Real.log_le_log (by linarith) h2)
      (Real.log_nonneg h1) (Real.sqrt_nonneg _)
  have m1 := mono (2 * X / 5) (by linarith) (by linarith)
  have m2 := mono (2 * X / 11) (by linarith) (by linarith)
  have m3 := mono (2 * X) (by linarith) (by linarith)
  have m4 : Real.log (2 * X + 3) ≤ √(2 * X + 3) * Real.log (2 * X + 3) :=
    le_mul_of_one_le_left hL0 (Real.one_le_sqrt.2 hy1)
  have hZ := sqrt_mul_log_le_linear_of_large X hXr
  have hl2 := Real.log_two_gt_d9
  have hl4 := log_four_eq_two_mul_log_two
  have c0 : (0 : ℝ) ≤ (primesModFourUpTo X).card := Nat.cast_nonneg _
  have hlX : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hc := mul_le_mul_of_nonneg_left hlX c0
  have hx2 : (0.6931471803 : ℝ) * X ≤ Real.log 2 * X :=
    mul_le_mul_of_nonneg_right hl2.le (by positivity)
  rw [hl4] at p5 p11
  nlinarith

end MumfordTateTateForms.CharacterModFourSums
