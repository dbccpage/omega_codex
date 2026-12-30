import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.ValuationLemmas

namespace PadicSections
namespace H

open Polynomial

theorem valuation_newton_step_le_sq {L : Type} [Field L] (B : ValuationSubring L) {n : ℕ} (_hn : 0 < n)
    (hnB : B.valuation (n : L) = 1) {U C Δ : L} (hCv : B.valuation C = 1)
    (hE : B.valuation (C ^ n - U) ≤ 1) (hΔ : Δ = -(C ^ n - U) / ((n : L) * C ^ (n - 1))) :
    B.valuation Δ = B.valuation (C ^ n - U) ∧
      B.valuation ((C + Δ) ^ n - U) ≤ B.valuation (C ^ n - U) ^ 2 := by
  have hD : B.valuation ((n : L) * C ^ (n - 1)) = 1 := by
    rw [map_mul, map_pow, hnB, hCv, one_pow, one_mul]
  have hD0 : (n : L) * C ^ (n - 1) ≠ 0 := by
    intro h; rw [h, map_zero] at hD; exact zero_ne_one hD
  have hΔv : B.valuation Δ = B.valuation (C ^ n - U) := by
    rw [hΔ, map_div₀, Valuation.map_neg, hD, div_one]
  refine ⟨hΔv, ?_⟩
  have hCB : C ∈ B := (B.valuation_le_one_iff C).1 hCv.le
  have hΔB : Δ ∈ B := (B.valuation_le_one_iff Δ).1 (hΔv ▸ hE)
  obtain ⟨R, hR⟩ := binomExpansion (X ^ n : B[X]) ⟨C, hCB⟩ ⟨Δ, hΔB⟩
  simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C] at hR
  have h2 := congrArg Subtype.val hR
  push_cast at h2
  have hDΔ : (n : L) * C ^ (n - 1) * Δ = -(C ^ n - U) := by
    rw [hΔ, mul_div_assoc', mul_div_right_comm, div_self hD0, one_mul]
  have h3 : (C + Δ) ^ n - U = (R : L) * Δ ^ 2 := by
    rw [h2]; linear_combination hDΔ
  rw [h3, map_mul, map_pow, hΔv]
  have hR1 : B.valuation (R : L) ≤ 1 := (B.valuation_le_one_iff _).2 R.2
  exact mul_le_of_le_one_left' hR1

theorem newton_approximate_nthRoot {L : Type} [Field L] (B : ValuationSubring L) (S : Subfield L) {n : ℕ}
    (hn : 0 < n) (hnB : B.valuation (n : L) = 1) {U C0 : L} (hU : U ∈ S) (hC0 : C0 ∈ S)
    (hC0v : B.valuation C0 = 1) (hε : B.valuation (C0 ^ n - U) < 1) :
    ∀ N : ℕ, ∃ C ∈ S, B.valuation (C - C0) < 1 ∧
      B.valuation (C ^ n - U) ≤ B.valuation (C0 ^ n - U) ^ (N + 1) := by
  set ε := B.valuation (C0 ^ n - U) with hεdef
  intro N
  induction N with
  | zero => exact ⟨C0, hC0, by rw [sub_self, map_zero]; exact zero_lt_one, by rw [zero_add, pow_one]⟩
  | succ N ih =>
    obtain ⟨C, hCS, hC1, hC2⟩ := ih
    have hCv : B.valuation C = 1 := by
      rw [Valuation.map_eq_of_sub_lt B.valuation (x := C0) (y := C) (by rw [hC0v]; exact hC1), hC0v]
    have hεN : ε ^ (N + 1) ≤ ε := by
      calc ε ^ (N + 1) ≤ ε ^ 1 := pow_le_pow_right_of_le_one' hε.le (by omega)
        _ = ε := pow_one ε
    have hE : B.valuation (C ^ n - U) ≤ 1 := (hC2.trans hεN).trans hε.le
    obtain ⟨hΔv, hΔ2⟩ := valuation_newton_step_le_sq B hn hnB hCv hE rfl
    refine ⟨C + -(C ^ n - U) / ((n : L) * C ^ (n - 1)), ?_, ?_, ?_⟩
    · exact S.add_mem hCS (S.div_mem (S.neg_mem (S.sub_mem (S.pow_mem hCS _) hU))
        (S.mul_mem (natCast_mem S n) (S.pow_mem hCS _)))
    · have : C + -(C ^ n - U) / ((n : L) * C ^ (n - 1)) - C0 =
          -(C ^ n - U) / ((n : L) * C ^ (n - 1)) + (C - C0) := by ring
      rw [this]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hC1)
      rw [hΔv]
      exact lt_of_le_of_lt (hC2.trans hεN) hε
    · calc _ ≤ B.valuation (C ^ n - U) ^ 2 := hΔ2
        _ ≤ (ε ^ (N + 1)) ^ 2 := pow_le_pow_left' hC2 2
        _ = ε ^ (2 * N + 2) := by rw [← pow_mul]; ring_nf
        _ ≤ ε ^ (N + 1 + 1) := pow_le_pow_right_of_le_one' hε.le (by omega)

end H
end PadicSections
