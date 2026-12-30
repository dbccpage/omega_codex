import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.AdeleInclusionComplex
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Complex
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily

theorem exp_param (a b : ℝ) (h : ∀ s : ℝ, exp (↑s * ↑a * I) = exp (↑s * ↑b * I)) : a = b := by
  by_contra hab
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  have h2 : exp (↑(Real.pi / (a - b) * (a - b)) * I) = 1 := by
    rw [show (↑(Real.pi / (a - b) * (a - b)) : ℂ) * I = ↑(Real.pi / (a - b)) * ↑a * I - ↑(Real.pi / (a - b)) * ↑b * I by
      push_cast; ring, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  rw [div_mul_cancel₀ _ hne, Complex.exp_pi_mul_I] at h2
  norm_num at h2

theorem cpow_exp (s : ℝ) (u : ℂ) : ((Real.exp s : ℝ) : ℂ) ^ u = exp (↑s * u) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
  · simp [Real.pi_pos]
  · simp [Real.pi_pos.le]

theorem realCharacter_neg_one (e : ℕ) (u : ℂ) : ArchimedeanLanglandsParameter.realQuasiCharacter e u (-1) = (-1) ^ e := by
  simp [ArchimedeanLanglandsParameter.realQuasiCharacter]

theorem realCharacter_exp₃ (e : ℕ) (t s : ℝ) : ArchimedeanLanglandsParameter.realQuasiCharacter e (↑t * I) (Real.exp s) = exp (↑s * ↑t * I) := by
  simp only [ArchimedeanLanglandsParameter.realQuasiCharacter, sign_pos (Real.exp_pos s), abs_of_pos (Real.exp_pos s), cpow_exp]
  simp [mul_assoc]

theorem complexCharacter_neg_one (k : ℤ) (u : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter k u (-1) = (-1) ^ k.natAbs := by
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, norm_neg, norm_one, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp
  · simp [zpow_neg, ← inv_pow]

theorem complexCharacter_exp₃ (k : ℤ) (t s : ℝ) : ArchimedeanLanglandsParameter.complexQuasiCharacter k (↑t * I) ((Real.exp s : ℝ) : ℂ) = exp (↑s * ↑(2 * t) * I) := by
  have h1 : ‖((Real.exp s : ℝ) : ℂ)‖ = Real.exp s := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, h1]
  rw [div_self (by exact_mod_cast (Real.exp_pos s).ne'), one_zpow, one_mul, cpow_exp]
  push_cast; ring_nf

theorem complexCharacter_exp_mul_I₂ (k : ℤ) (t s : ℝ) : ArchimedeanLanglandsParameter.complexQuasiCharacter k (↑t * I) (exp (↑s * I)) = exp (↑s * ↑(k : ℝ) * I) := by
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
  rw [← Complex.exp_int_mul]
  push_cast; ring_nf

theorem conj_exp_ofReal_mul_I (s : ℝ) : (starRingEnd ℂ) (exp (↑s * I)) = exp (↑(-s) * I) := by
  rw [← Complex.exp_conj]; simp

theorem int_param (a b : ℤ) (h : ∀ s : ℝ, exp (↑s * ↑(a : ℝ) * I) = exp (↑s * ↑(b : ℝ) * I)) : a = b := by
  exact_mod_cast exp_param _ _ h

end ArtinGaloisProofs.DeterminantRankOneFamily
