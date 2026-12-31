import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.EntireQuotients
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem ineq_12 (x : ℝ) (hx : 0 ≤ x) : (1 + 2 * x) ^ (3 / 2 : ℝ) ≤ 12 * (x ^ (3 / 2 : ℝ) + 1) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ x = s ^ 2 := ⟨Real.sqrt x, Real.sqrt_nonneg x, (Real.sq_sqrt hx).symm⟩
  rw [rpow32 _ (by positivity), rpow32 _ (by positivity), Real.sqrt_sq hs]
  have h1 : Real.sqrt (1 + 2 * s ^ 2) ≤ 1 + 3 / 2 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc (1 + 2 * s ^ 2) * Real.sqrt (1 + 2 * s ^ 2) ≤ (1 + 2 * s ^ 2) * (1 + 3 / 2 * s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 12 * (s ^ 2 * s + 1) := by nlinarith [mul_nonneg hs (sq_nonneg (s - 1)), sq_nonneg (s - 1), sq_nonneg s]

theorem ineq_shift (z : ℂ) : ‖1 + 2 * z‖ ^ (3 / 2 : ℝ) / 128 ≤ ‖z‖ ^ (3 / 2 : ℝ) / 8 + 1 := by
  have h1 : ‖1 + 2 * z‖ ≤ 1 + 2 * ‖z‖ := by
    calc ‖1 + 2 * z‖ ≤ ‖(1 : ℂ)‖ + ‖2 * z‖ := norm_add_le _ _
      _ = 1 + 2 * ‖z‖ := by simp
  have h2 : ‖1 + 2 * z‖ ^ (3 / 2 : ℝ) ≤ (1 + 2 * ‖z‖) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
  have h3 := ineq_12 ‖z‖ (norm_nonneg _)
  have h4 : 0 ≤ ‖z‖ ^ (3 / 2 : ℝ) := by positivity
  linarith

theorem log_le_two_sqrt (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (1 + x) = 2 * Real.log (Real.sqrt (1 + x)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log (Real.sqrt (1 + x)) ≤ Real.sqrt (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
  have h3 : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  linarith

theorem poly_le_exp (A : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ A ≤ K * Real.exp (x ^ (3 / 2 : ℝ) / 128) := by
  set A' := max A 0 with hA'
  have hA0 : 0 ≤ A' := le_max_right _ _
  set P := (1 + 256 * A') ^ A' with hPd
  have hP : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  refine ⟨P + 1, by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ 1 + x := by linarith
  have hAA : (1 + x) ^ A ≤ (1 + x) ^ A' := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have hE : 1 ≤ Real.exp (x ^ (3 / 2 : ℝ) / 128) := Real.one_le_exp (by positivity)
  have hPE : Real.exp (x ^ (3 / 2 : ℝ) / 128) ≤ (P + 1) * Real.exp (x ^ (3 / 2 : ℝ) / 128) := by
    have := Real.exp_pos (x ^ (3 / 2 : ℝ) / 128)
    nlinarith
  refine hAA.trans ?_
  by_cases hxs : x ≤ 256 * A'
  · have h1 : (1 + x) ^ A' ≤ P := Real.rpow_le_rpow (by linarith) (by linarith) hA0
    calc (1 + x) ^ A' ≤ P := h1
      _ ≤ (P + 1) * 1 := by linarith
      _ ≤ (P + 1) * Real.exp (x ^ (3 / 2 : ℝ) / 128) := mul_le_mul_of_nonneg_left hE (by linarith)
  · push Not at hxs
    have hl := log_le_two_sqrt x hx
    have h32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := rpow32 x hx
    have key : A' * Real.log (1 + x) ≤ x ^ (3 / 2 : ℝ) / 128 := by
      rw [h32]
      calc A' * Real.log (1 + x) ≤ A' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl hA0
        _ = (2 * A') * Real.sqrt x := by ring
        _ ≤ (x / 128) * Real.sqrt x := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)
        _ = x * Real.sqrt x / 128 := by ring
    have : (1 + x) ^ A' ≤ Real.exp (x ^ (3 / 2 : ℝ) / 128) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      exact Real.exp_le_exp.2 key
    exact this.trans hPE

end ArtinGaloisProofs.a12_as
