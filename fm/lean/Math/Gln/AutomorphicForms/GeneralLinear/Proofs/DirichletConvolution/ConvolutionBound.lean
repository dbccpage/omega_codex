import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletConvolution.DivisorBound

open Finset

namespace GeneralLinearForms.Proofs₂.DirichletConvolutionBound
open GeneralLinearForms.GammaFactors

lemma bd (a b : ℕ → ℂ) (h1 : a 1 = 1) (η Ca Cb D : ℝ)
    (ha : ∀ n ≠ 0, ‖a n‖ ≤ Ca * (n : ℝ) ^ η) (hb : ∀ n ≠ 0, ‖b n‖ ≤ Cb * (n : ℝ) ^ η)
    (hD : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ D * (n : ℝ) ^ η) (n : ℕ) (hn : n ≠ 0) :
    ‖LSeries.convolution a b n‖ ≤ Ca * Cb * D * (n : ℝ) ^ (η + η) := by
  have hCa : 0 ≤ Ca := by
    have := ha 1 one_ne_zero
    simp [h1] at this
    linarith
  have hCb : 0 ≤ Cb * (n : ℝ) ^ η := (norm_nonneg _).trans (hb n hn)
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hCb' : 0 ≤ Cb := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (Real.rpow_pos_of_pos hnp η)
    linarith
  rw [LSeries.convolution_def]
  simp only
  calc ‖∑ x ∈ n.divisorsAntidiagonal, a x.1 * b x.2‖
      ≤ ∑ x ∈ n.divisorsAntidiagonal, ‖a x.1 * b x.2‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, Ca * Cb * (n : ℝ) ^ η := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
        have n1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hx1; exact hn hx1.symm
        have n2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx1; exact hn hx1.symm
        rw [norm_mul]
        calc ‖a x.1‖ * ‖b x.2‖ ≤ (Ca * (x.1 : ℝ) ^ η) * (Cb * (x.2 : ℝ) ^ η) :=
              mul_le_mul (ha _ n1) (hb _ n2) (norm_nonneg _) ((norm_nonneg _).trans (ha _ n1))
          _ = Ca * Cb * (n : ℝ) ^ η := by
              rw [← hx1]; push_cast
              rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ = (n.divisors.card : ℝ) * (Ca * Cb * (n : ℝ) ^ η) := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => Ca * Cb * (n : ℝ) ^ η), Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ (D * (n : ℝ) ^ η) * (Ca * Cb * (n : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_right (hD n hn) (by positivity)
    _ = _ := by rw [Real.rpow_add hnp]; ring

end GeneralLinearForms.Proofs₂.DirichletConvolutionBound
