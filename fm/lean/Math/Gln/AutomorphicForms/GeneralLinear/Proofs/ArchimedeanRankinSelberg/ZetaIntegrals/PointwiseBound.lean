import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentSchwartzIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.LeftInequalities

open Finset

namespace GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃

theorem one (m w σ ε : ℝ) (n j : ℕ) (hm : 0 < m) :
    (m ^ (σ + ((n : ℝ) - 1) / 2) * m ^ (2 * (j : ℝ) - n) * (m⁻¹ ^ j * w)) ^ 2 =
      (m ^ (1 - ε) * m ^ (2 * (j : ℝ) - n)) * (m ^ (2 * σ + ε - 1 - 1) * w ^ 2) := by
  have e1 : m⁻¹ ^ j = m ^ (-(j : ℝ)) := by rw [Real.rpow_neg hm.le, Real.rpow_natCast, inv_pow]
  rw [e1, ← Real.rpow_add hm, ← Real.rpow_add hm, ← mul_assoc, ← Real.rpow_add hm, mul_pow, sq (m ^ _), ← Real.rpow_add hm,
    ← mul_assoc, ← Real.rpow_add hm]
  congr 2; ring

theorem tail (x : ℝ) (hx : 1 ≤ x) (A Nt : ℕ) : x ^ A * ((x ^ (Nt + A))⁻¹) ^ 2 ≤ (x ^ Nt)⁻¹ := by
  have h0 : 0 < x := by linarith
  have e : x ^ A * ((x ^ (Nt + A))⁻¹) ^ 2 = (x ^ Nt)⁻¹ * (x ^ (Nt + A))⁻¹ := by
    rw [pow_add]; field_simp
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hx))

theorem sum_le_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have := hf a
    have h1 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i _ => hf i
    nlinarith

theorem pw (n : ℕ) (m x : Fin n → ℝ) (hm : ∀ j, 0 < m j) (hx : ∀ j, 1 ≤ x j) (a L σ ε : ℝ) (A Nt : ℕ) (ha : 0 ≤ a) (hL : 1 ≤ L) (hLx : L ≤ ∏ j, x j) :
    a * (∏ j, m j) ^ (σ + ((n : ℝ) - 1) / 2) * (∏ j : Fin n, m j ^ (2 * (j.val : ℝ) - n)) * (∏ j : Fin n, (m j)⁻¹ ^ j.val * ((x j) ^ (Nt + A))⁻¹) ≤
      (a ^ 2 / L ^ A * (∏ j, m j) ^ (1 - ε) * (∏ j : Fin n, m j ^ (2 * (j.val : ℝ) - n)) + ∏ j, m j ^ (2 * σ + ε - 1 - 1) * ((x j) ^ Nt)⁻¹) / 2 := by
  have hL0 : 0 < L := by linarith
  have hx0 : ∀ j, 0 < x j := fun j => by linarith [hx j]
  have hp : ∀ p : ℝ, (∏ j, m j) ^ p = ∏ j, m j ^ p := fun p => (Real.finsetProd_rpow _ _ (fun j _ => (hm j).le) p).symm
  have hY : L ^ A * ∏ j, m j ^ (2 * σ + ε - 1 - 1) * (((x j) ^ (Nt + A))⁻¹) ^ 2 ≤ ∏ j, m j ^ (2 * σ + ε - 1 - 1) * ((x j) ^ Nt)⁻¹ := by
    calc _ ≤ (∏ j, x j) ^ A * ∏ j, m j ^ (2 * σ + ε - 1 - 1) * (((x j) ^ (Nt + A))⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0.le hLx A) (prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hm j).le _) (by have := hx0 j; positivity))
      _ = ∏ j, m j ^ (2 * σ + ε - 1 - 1) * (x j ^ A * (((x j) ^ (Nt + A))⁻¹) ^ 2) := by
          rw [← prod_pow, ← prod_mul_distrib]; exact prod_congr rfl fun j _ => by ring
      _ ≤ _ := prod_le_prod₀ (fun j _ => mul_nonneg (Real.rpow_nonneg (hm j).le _) (by have := hx0 j; positivity))
          fun j _ => mul_le_mul_of_nonneg_left (tail _ (hx j) A Nt) (Real.rpow_nonneg (hm j).le _)
  refine (LeftSquareIntegral.le_mean_of_sq_eq_mul _ (a ^ 2 / L ^ A * (∏ j, m j) ^ (1 - ε) * (∏ j : Fin n, m j ^ (2 * (j.val : ℝ) - n)))
    (L ^ A * ∏ j, m j ^ (2 * σ + ε - 1 - 1) * (((x j) ^ (Nt + A))⁻¹) ^ 2) ?_ ?_ ?_ ?_).trans (by linarith)
  · exact mul_nonneg (mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (prod_nonneg fun j _ => (hm j).le) _)) (prod_nonneg fun j _ => Real.rpow_nonneg (hm j).le _))
      (prod_nonneg fun j _ => by have := hx0 j; have := hm j; positivity)
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (prod_nonneg fun j _ => (hm j).le) _)) (prod_nonneg fun j _ => Real.rpow_nonneg (hm j).le _)
  · exact mul_nonneg (by positivity) (prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hm j).le _) (by have := hx0 j; positivity))
  · rw [hp, hp]
    have e1 : a * (∏ j, m j ^ (σ + ((n : ℝ) - 1) / 2)) * (∏ j : Fin n, m j ^ (2 * (j.val : ℝ) - n)) * (∏ j : Fin n, (m j)⁻¹ ^ j.val * ((x j) ^ (Nt + A))⁻¹) =
        a * ∏ j : Fin n, (m j ^ (σ + ((n : ℝ) - 1) / 2) * m j ^ (2 * (j.val : ℝ) - n) * ((m j)⁻¹ ^ j.val * ((x j) ^ (Nt + A))⁻¹)) := by
      simp only [prod_mul_distrib]; ring
    rw [e1, mul_pow, ← prod_pow, prod_congr rfl fun j _ => one (m j) _ σ ε n j.val (hm j), prod_mul_distrib, prod_mul_distrib (f := fun j => m j ^ (1 - ε))]
    field_simp

end GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
