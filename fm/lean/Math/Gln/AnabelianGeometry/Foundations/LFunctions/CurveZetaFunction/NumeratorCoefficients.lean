import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem sub_one_mul_numerator_coeff_eq {q h : ℚ} {N S : ℤ → ℚ} (hN : ∀ k, (q - 1) * N k = S k - h) (n : ℤ) :
    (q - 1) * (N n - (q + 1) * N (n - 1) + q * N (n - 2)) =
      S n - (q + 1) * S (n - 1) + q * S (n - 2) := by
  linear_combination hN n - (q + 1) * hN (n - 1) + q * hN (n - 2)

theorem zeta_numerator_coeff_eq_zero_of_two_mul_genus_lt {q h : ℚ} {g : ℤ} {N S : ℤ → ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hN : ∀ k, (q - 1) * N k = S k - h) (hneg : ∀ k, k < 0 → S k = h)
    (hrr : ∀ k, q ^ g * S k = q ^ (k + 1) * S (2 * g - 2 - k)) (n : ℤ) (hn : 2 * g < n) :
    N n - (q + 1) * N (n - 1) + q * N (n - 2) = 0 := by
  have hS : ∀ k, 2 * g - 2 < k → q ^ g * S k = q ^ (k + 1) * h := by
    intro k hk
    rw [hrr k, hneg _ (by omega)]
  have hqg : q ^ g ≠ 0 := zpow_ne_zero _ hq0
  have h1 := hS n (by omega)
  have h2 := hS (n - 1) (by omega)
  have h3 := hS (n - 2) (by omega)
  set P := q ^ (n - 1) with hP
  have e1 : q ^ (n + 1) = P * q * q := by
    rw [hP, ← zpow_add_one₀ hq0, ← zpow_add_one₀ hq0]; ring_nf
  have e2 : q ^ (n - 1 + 1) = P * q := by rw [hP, ← zpow_add_one₀ hq0]
  have e3 : q ^ (n - 2 + 1) = P := by rw [hP]; ring_nf
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have hA := sub_one_mul_numerator_coeff_eq hN n
  have hsub : q - 1 ≠ 0 := sub_ne_zero.2 hq1
  have key : q ^ g * ((q - 1) * (N n - (q + 1) * N (n - 1) + q * N (n - 2))) = 0 := by
    rw [hA]
    linear_combination h1 - (q + 1) * h2 + q * h3
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hqg
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hsub
    · exact h'

theorem zeta_numerator_coeff_functional_equation {q h : ℚ} {g : ℤ} {N S : ℤ → ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hN : ∀ k, (q - 1) * N k = S k - h)
    (hrr : ∀ k, q ^ g * S k = q ^ (k + 1) * S (2 * g - 2 - k)) (n : ℤ) :
    q ^ g * (N n - (q + 1) * N (n - 1) + q * N (n - 2)) =
      q ^ n * (N (2 * g - n) - (q + 1) * N (2 * g - n - 1) + q * N (2 * g - n - 2)) := by
  have hsub : q - 1 ≠ 0 := sub_ne_zero.2 hq1
  apply mul_left_cancel₀ hsub
  have hA1 := sub_one_mul_numerator_coeff_eq hN n
  have hA2 := sub_one_mul_numerator_coeff_eq hN (2 * g - n)
  have h1 := hrr n
  have h2 := hrr (n - 1)
  have h3 := hrr (n - 2)
  have i2 : 2 * g - 2 - (n - 1) = 2 * g - n - 1 := by ring
  have i3 : 2 * g - 2 - (n - 2) = 2 * g - n := by ring
  have i1 : 2 * g - 2 - n = 2 * g - n - 2 := by ring
  rw [i2] at h2; rw [i3] at h3; rw [i1] at h1
  set P := q ^ (n - 1) with hP
  have e1 : q ^ (n + 1) = P * q * q := by
    rw [hP, ← zpow_add_one₀ hq0, ← zpow_add_one₀ hq0]; ring_nf
  have e2 : q ^ (n - 1 + 1) = P * q := by rw [hP, ← zpow_add_one₀ hq0]
  have e3 : q ^ (n - 2 + 1) = P := by rw [hP]; ring_nf
  have e4 : q ^ n = P * q := by rw [← e2]; ring_nf
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  rw [e4]
  calc (q - 1) * (q ^ g * (N n - (q + 1) * N (n - 1) + q * N (n - 2)))
      = q ^ g * ((q - 1) * (N n - (q + 1) * N (n - 1) + q * N (n - 2))) := by ring
    _ = q ^ g * (S n - (q + 1) * S (n - 1) + q * S (n - 2)) := by rw [hA1]
    _ = P * q * ((q - 1) * (N (2 * g - n) - (q + 1) * N (2 * g - n - 1) + q * N (2 * g - n - 2))) := by
        rw [hA2]; linear_combination h1 - (q + 1) * h2 + q * h3
    _ = _ := by ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
