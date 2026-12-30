import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.CompleteSymmetricFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.ZetaIntegralTerm

open Matrix MeasureTheory Complex
open scoped Classical Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
open GeneralLinearForms.GodementJacquet GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.SphericalZetaIntegral GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral

theorem complete_symmetric_at_one {A : Type} [Ring A] (e : ℕ → A) (m j : ℕ) : hsn e m 1 j = hs e m j := by
  have : hsn e m 1 j = ∑ i ∈ Finset.range (j + 1), hs e m i * hsn e m 0 (j - i) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hsn]
  rw [this, Finset.sum_eq_single j]
  · simp [hsn]
  · intro i hi hne
    have : j - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    simp [hsn, this]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h

theorem fin_series (β : Multiset ℂ) (m : ℕ) (C₀ : ℝ)
    (H : ∀ X : ℂ, ‖X‖ * C₀ < 1 → (∑' j, hsn (fun i => β.esymm i) m 1 j * X ^ j) * eulerFactorPolynomial β X ^ 1 = 1) {C X I : ℂ} (hX : ‖X‖ * C₀ < 1)
    (h : HasSum (fun j : ℕ => C * (hs (fun i => β.esymm i) m j * X ^ j)) I) : eulerFactorPolynomial β X * I = C := by
  have h1 := H X hX
  simp only [complete_symmetric_at_one, pow_one] at h1
  rw [← h.tsum_eq, tsum_mul_left, mul_left_comm, mul_comm (eulerFactorPolynomial β X), h1, mul_one]

theorem sqrt_pow_mul_cexp_mul_inv_pow_eq_cpow_neg (Q : ℝ) (hQ : 0 < Q) (m : ℕ) (s : ℂ) :
    ((√Q ^ m : ℝ) : ℂ) * (cexp ((s - ((m + 1 : ℕ) + 1) / 2) * (Real.log Q⁻¹ : ℝ)) * ((Q⁻¹ ^ (m + 1) : ℝ) : ℂ)) = (Q : ℂ) ^ (-s) := by
  set L := Real.log Q with hL
  have hq : Q = Real.exp L := (Real.exp_log hQ).symm
  have hs : √Q = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hQ.le (Real.exp_pos _).le, ← Real.exp_add]; rw [add_halves]; exact hq
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [cpow_def_of_ne_zero hQc, ← ofReal_log hQ.le, ← hL, Real.log_inv, ← hL, hs]
  have h1 : ((Q⁻¹ ^ (m + 1) : ℝ) : ℂ) = cexp (-(m + 1 : ℕ) * L) := by
    rw [hq, ← Real.exp_neg, ← Real.exp_nat_mul]; push_cast; congr 1; ring
  have h2 : ((Real.exp (L / 2) ^ m : ℝ) : ℂ) = cexp ((m : ℕ) * (L / 2)) := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [h1, h2, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem term' (Q : ℝ) (hQ : 0 < Q) (m : ℕ) (s h F : ℂ) (vol : ℝ) (j : ℕ) :
    (vol : ℂ) * F * (h * ((Q : ℂ) ^ (-s)) ^ j) = (((Q ^ j)⁻¹ ^ (m + 1) * vol : ℝ) : ℂ) *
      (((√Q : ℝ) : ℂ) ^ (j * m) * h * F * cexp ((s - ((m + 1 : ℕ) + 1) / 2) * Real.log (Q ^ j)⁻¹)) := by
  have h1 : cexp ((s - ((m + 1 : ℕ) + 1) / 2) * Real.log (Q ^ j)⁻¹) = cexp ((s - ((m + 1 : ℕ) + 1) / 2) * (Real.log Q⁻¹ : ℝ)) ^ j := by
    rw [← inv_pow, Real.log_pow, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : (Q ^ j)⁻¹ ^ (m + 1) = (Q⁻¹ ^ (m + 1)) ^ j := by
    rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have h3 : ((√Q : ℝ) : ℂ) ^ (j * m) = (((√Q : ℝ) : ℂ) ^ m) ^ j := by rw [← pow_mul, mul_comm]
  rw [h1, h2, h3, ← sqrt_pow_mul_cexp_mul_inv_pow_eq_cpow_neg Q hQ m s]
  push_cast
  ring

theorem far (Q : ℝ) (hQ : 1 < Q) (C₀ : ℝ) (s : ℂ) (hs : Real.log (|C₀| + 1) / Real.log Q < s.re) : ‖(Q : ℂ) ^ (-s)‖ * C₀ < 1 := by
  have h0 : 0 < Q := by linarith
  have hl : 0 < Real.log Q := Real.log_pos hQ
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, neg_re, Real.rpow_neg h0.le]
  have h1 : |C₀| + 1 < Q ^ s.re := by
    rw [Real.rpow_def_of_pos h0, ← Real.log_lt_iff_lt_exp (by positivity)]
    rw [div_lt_iff₀ hl] at hs; linarith
  have h2 : 0 < Q ^ s.re := by positivity
  rw [inv_mul_lt_iff₀ h2, mul_one]
  linarith [le_abs_self C₀]

end GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
