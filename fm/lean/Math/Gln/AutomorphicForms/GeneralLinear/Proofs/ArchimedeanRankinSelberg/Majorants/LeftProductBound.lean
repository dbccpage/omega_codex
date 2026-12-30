import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.LeftCoordinateBounds

open Finset

namespace GeneralLinearForms.Proofs₂.LeftMajorant

theorem wbound (r c K₀ N₁ : ℕ) (A H z w C Bm : ℝ) (hA : 1 ≤ A) (hz : 1 ≤ z) (hH : 0 ≤ H) (hw0 : 0 ≤ w) (hB : 0 ≤ Bm)
    (hw : w * (A * z) ^ (r * N₁ + c + K₀) ≤ C * Bm * (H * z) ^ c) :
    w ≤ |C| * Bm * H ^ c * (A ^ (r * N₁))⁻¹ * (z ^ K₀)⁻¹ := by
  have hA0 : 0 < A := by linarith
  have hz0 : 0 < z := by linarith
  have h1 : A ^ (r * N₁) * z ^ c * z ^ K₀ ≤ (A * z) ^ (r * N₁ + c + K₀) := by
    rw [mul_pow, pow_add, pow_add, pow_add, pow_add]
    have a1 : 1 ≤ A ^ c * A ^ K₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hA)
    have a2 : 1 ≤ z ^ (r * N₁) := one_le_pow₀ hz
    have a3 : 1 ≤ (A ^ c * A ^ K₀) * z ^ (r * N₁) := one_le_mul_of_one_le_of_one_le a1 a2
    calc A ^ (r * N₁) * z ^ c * z ^ K₀ = (A ^ (r * N₁) * z ^ c * z ^ K₀) * 1 := (mul_one _).symm
      _ ≤ (A ^ (r * N₁) * z ^ c * z ^ K₀) * ((A ^ c * A ^ K₀) * z ^ (r * N₁)) :=
          mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = _ := by ring
  have h2 : w * (A ^ (r * N₁) * z ^ c * z ^ K₀) ≤ |C| * Bm * (H ^ c * z ^ c) :=
    calc _ ≤ w * (A * z) ^ (r * N₁ + c + K₀) := mul_le_mul_of_nonneg_left h1 hw0
      _ ≤ C * Bm * (H * z) ^ c := hw
      _ ≤ |C| * Bm * (H ^ c * z ^ c) := by
          rw [mul_pow]; gcongr; exact le_abs_self C
  have hp : 0 < A ^ (r * N₁) * z ^ c * z ^ K₀ := by positivity
  have h3 : w ≤ |C| * Bm * (H ^ c * z ^ c) / (A ^ (r * N₁) * z ^ c * z ^ K₀) := (le_div_iff₀ hp).2 h2
  refine h3.trans (le_of_eq ?_)
  field_simp

theorem asm (r c r₁ K₀ Nt N₁ d : ℕ) (hd : 1 ≤ d) (u e : Fin r → ℝ) (A z Yn w w' C D Bm : ℝ)
    (hu : ∀ i, 0 < u i) (hA : 1 ≤ A) (hAj : ∀ j, (u j)⁻¹ ≤ A) (hz : 1 ≤ z) (hw0 : 0 ≤ w) (hw0' : 0 ≤ w') (hB : 0 ≤ Bm) (hYn : 0 ≤ Yn)
    (hw : w * (A * z) ^ (r * N₁ + c + K₀) ≤ C * Bm * ((∏ i, max (u i) (u i)⁻¹) * z) ^ c)
    (hw' : w' ≤ D * (∏ i, max (u i) (u i)⁻¹) ^ r₁)
    (hY : 1 + Yn ≤ z * ∏ i, (1 + u i))
    (h1 : ∀ i, ((c + r₁ : ℕ) : ℝ) - N₁ ≤ d * e i) (h2 : ∀ i, e i ≤ -((c + r₁ + K₀ + Nt : ℕ) : ℝ)) :
    w * w' * ∏ i, ((u i) ^ d) ^ (e i) ≤
      Bm * (|C| * |D| * (2 ^ (c + r₁ + K₀ + Nt)) ^ r * (∏ i, ((1 + u i) ^ Nt)⁻¹) * ((1 + Yn) ^ K₀)⁻¹) := by
  set H := ∏ i, max (u i) (u i)⁻¹ with hHd
  set P := ∏ i, (1 + u i) with hPd
  set Q := ∏ i, ((u i) ^ d) ^ (e i) with hQd
  have hH : 0 ≤ H := prod_nonneg fun i _ => le_max_of_le_left (hu i).le
  have hP : 0 < P := prod_pos fun i _ => by linarith [hu i]
  have hQ : 0 ≤ Q := prod_nonneg fun i _ => Real.rpow_nonneg (pow_nonneg (hu i).le _) _
  have hz0 : 0 < z := by linarith
  have s1 := wbound r c K₀ N₁ A H z w C Bm hA hz hH hw0 hB hw
  have s2 : w' ≤ |D| * H ^ r₁ := hw'.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (pow_nonneg hH _))
  have s3 := inv_pow_le_prod_min_one_pow r N₁ u A hA hu hAj
  have s4 : (z ^ K₀)⁻¹ ≤ P ^ K₀ * ((1 + Yn) ^ K₀)⁻¹ := by
    have hy : (0 : ℝ) < (1 + Yn) ^ K₀ := by positivity
    rw [le_mul_inv_iff₀ hy, inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hY _
  have s5 : H ^ (c + r₁) * P ^ K₀ * (∏ j, (min 1 (u j)) ^ N₁) * Q ≤ (2 ^ (c + r₁ + K₀ + Nt)) ^ r * ∏ i, ((1 + u i) ^ Nt)⁻¹ := by
    have : (2 ^ (c + r₁ + K₀ + Nt) : ℝ) ^ r * ∏ i, ((1 + u i) ^ Nt)⁻¹ = ∏ i : Fin r, (2 ^ (c + r₁ + K₀ + Nt) * ((1 + u i) ^ Nt)⁻¹) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [this, hHd, hPd, hQd, ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => coord (c + r₁) K₀ Nt N₁ d hd (u i) (e i) (hu i) (h1 i) (h2 i)
    have := hu i
    have : 0 ≤ ((u i) ^ d) ^ (e i) := Real.rpow_nonneg (pow_nonneg (hu i).le _) _
    positivity
  have hm : 0 ≤ ∏ j, (min 1 (u j)) ^ N₁ := prod_nonneg fun j _ => pow_nonneg (le_min zero_le_one (hu j).le) _
  have hyi : 0 ≤ ((1 + Yn) ^ K₀)⁻¹ := by positivity
  calc w * w' * Q ≤ (|C| * Bm * H ^ c * (∏ j, (min 1 (u j)) ^ N₁) * (P ^ K₀ * ((1 + Yn) ^ K₀)⁻¹)) * (|D| * H ^ r₁) * Q := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (s1.trans ?_) s2 hw0' (by positivity)) hQ
        exact mul_le_mul (mul_le_mul_of_nonneg_left s3 (by positivity)) s4 (by positivity) (by positivity)
    _ = Bm * (|C| * |D| * (H ^ (c + r₁) * P ^ K₀ * (∏ j, (min 1 (u j)) ^ N₁) * Q) * ((1 + Yn) ^ K₀)⁻¹) := by rw [pow_add]; ring
    _ ≤ Bm * (|C| * |D| * ((2 ^ (c + r₁ + K₀ + Nt)) ^ r * ∏ i, ((1 + u i) ^ Nt)⁻¹) * ((1 + Yn) ^ K₀)⁻¹) := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.LeftMajorant
