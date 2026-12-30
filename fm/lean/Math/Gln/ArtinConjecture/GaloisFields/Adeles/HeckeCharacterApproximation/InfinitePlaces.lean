import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.CircleEstimates
set_option autoImplicit false
open NumberField Complex
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂

theorem rexp_cpow (s : ℝ) (u : ℂ) : ((Real.exp s : ℝ) : ℂ) ^ u = Complex.exp (s * u) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos s).ne'), ← Complex.ofReal_log (Real.exp_pos s).le,
    Real.log_exp]

theorem realCharacter_neg_one₂ (e : ℕ) (u : ℂ) : ArchimedeanLanglandsParameter.realQuasiCharacter e u (-1) = (-1) ^ e := by
  simp [ArchimedeanLanglandsParameter.realQuasiCharacter]

theorem realCharacter_exp₄ (e : ℕ) (t s : ℝ) : ArchimedeanLanglandsParameter.realQuasiCharacter e (t * I) (Real.exp s) = Complex.exp ((t * s : ℝ) * I) := by
  rw [ArchimedeanLanglandsParameter.realQuasiCharacter, abs_of_pos (Real.exp_pos s), rexp_cpow, sign_pos (Real.exp_pos s)]
  simp only [SignType.coe_one, Complex.ofReal_one, one_pow, one_mul]
  push_cast; ring_nf

theorem complexCharacter_circle (k : ℤ) (u : ℂ) (z : Circle) : ArchimedeanLanglandsParameter.complexQuasiCharacter k u z = (z : ℂ) ^ k := by
  simp [ArchimedeanLanglandsParameter.complexQuasiCharacter, Circle.norm_coe]

theorem complexCharacter_exp₄ (k : ℤ) (t s : ℝ) : ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) (Real.exp s : ℂ) = Complex.exp ((2 * t * s : ℝ) * I) := by
  have h : ‖((Real.exp s : ℝ) : ℂ)‖ = Real.exp s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
  rw [ArchimedeanLanglandsParameter.complexQuasiCharacter, h, div_self (by exact_mod_cast (Real.exp_pos s).ne'), _root_.one_zpow, one_mul, rexp_cpow]
  push_cast; ring_nf

theorem exp_diff (a b : ℝ) : ‖Complex.exp (a * I) - Complex.exp (b * I)‖ = ‖Complex.exp ((a - b : ℝ) * I) - 1‖ := by
  have e : Complex.exp (a * I) - Complex.exp (b * I) = Complex.exp (b * I) * (Complex.exp ((a - b : ℝ) * I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem eq_and_abs_sub_lt_of_realCharacter_close {e e' : Bool} {t t' d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1)
    (hm : ‖ArchimedeanLanglandsParameter.realQuasiCharacter e'.toNat (t' * I) (-1) - ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) (-1)‖ < d / 2)
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ArchimedeanLanglandsParameter.realQuasiCharacter e'.toNat (t' * I) (Real.exp s) - ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) (Real.exp s)‖ < d / 2) :
    e' = e ∧ |t' - t| < d := by
  refine ⟨?_, t_close h0 h1 fun s hs' => ?_⟩
  · rw [realCharacter_neg_one₂, realCharacter_neg_one₂] at hm
    cases e <;> cases e' <;> norm_num at hm ⊢ <;> linarith
  · have := hs s hs'
    rw [realCharacter_exp₄, realCharacter_exp₄, exp_diff] at this
    convert this using 4; push_cast; ring

theorem eq_and_abs_sub_lt_of_complexCharacter_close {k k' : ℤ} {t t' d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1)
    (hz : ∀ z : Circle, ‖ArchimedeanLanglandsParameter.complexQuasiCharacter k' (t' * I) z - ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) z‖ < d / 2)
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ArchimedeanLanglandsParameter.complexQuasiCharacter k' (t' * I) (Real.exp s : ℂ) - ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) (Real.exp s : ℂ)‖ < d / 2) :
    k' = k ∧ |t' - t| < d := by
  refine ⟨?_, ?_⟩
  · have := zpow_triv (m := k' - k) fun z => by
      have h := hz z
      rw [complexCharacter_circle, complexCharacter_circle] at h
      have hz0 : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
      have e : (z : ℂ) ^ k' - (z : ℂ) ^ k = (z : ℂ) ^ k * ((z : ℂ) ^ (k' - k) - 1) := by
        rw [mul_sub, ← zpow_add₀ hz0, mul_one]; ring_nf
      rw [e, norm_mul, norm_zpow, Circle.norm_coe, _root_.one_zpow, one_mul] at h
      linarith
    omega
  · have := t_close (a := 2 * (t' - t)) h0 h1 fun s hs' => by
      have h := hs s hs'
      rw [complexCharacter_exp₄, complexCharacter_exp₄, exp_diff] at h
      convert h using 4; push_cast; ring
    rw [abs_mul, abs_two] at this
    have := abs_nonneg (t' - t)
    linarith

end ArtinGaloisProofs.HeckeCharacterApproximation₂
