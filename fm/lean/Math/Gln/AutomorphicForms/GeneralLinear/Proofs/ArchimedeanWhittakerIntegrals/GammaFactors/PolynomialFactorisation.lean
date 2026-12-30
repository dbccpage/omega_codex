import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.FiniteOrderLemmas

open Complex Polynomial GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorReduction
open GeneralLinearForms.Proofs₂.FiniteOrderEntire

theorem finiteOrder_add (E E' : ℂ → ℂ) (h : IsEntireFiniteOrderInStrips E) (h' : IsEntireFiniteOrderInStrips E') : IsEntireFiniteOrderInStrips fun s => E s + E' s := by
  refine ⟨h.1.add h'.1, fun A => ?_⟩
  obtain ⟨C, ρ, hC⟩ := h.2 A
  obtain ⟨C', ρ', hC'⟩ := h'.2 A
  refine ⟨|C| + |C'|, max ρ ρ', fun s hs => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  have e1 : Real.exp ((1 + ‖s‖) ^ ρ) ≤ Real.exp ((1 + ‖s‖) ^ max ρ ρ') :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
  have e2 : Real.exp ((1 + ‖s‖) ^ ρ') ≤ Real.exp ((1 + ‖s‖) ^ max ρ ρ') :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _))
  calc ‖E s + E' s‖ ≤ ‖E s‖ + ‖E' s‖ := norm_add_le _ _
    _ ≤ C * Real.exp ((1 + ‖s‖) ^ ρ) + C' * Real.exp ((1 + ‖s‖) ^ ρ') := add_le_add (hC s hs) (hC' s hs)
    _ ≤ |C| * Real.exp ((1 + ‖s‖) ^ ρ) + |C'| * Real.exp ((1 + ‖s‖) ^ ρ') :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ |C| * Real.exp ((1 + ‖s‖) ^ max ρ ρ') + |C'| * Real.exp ((1 + ‖s‖) ^ max ρ ρ') :=
      add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
    _ = _ := by ring

theorem finiteOrder_id : IsEntireFiniteOrderInStrips fun s => s := by
  refine ⟨differentiable_id, fun _ => ⟨1, 1, fun s _ => ?_⟩⟩
  rw [Real.rpow_one, one_mul]
  linarith [Real.add_one_le_exp (1 + ‖s‖)]

theorem finiteOrder_fun_mul (E E' : ℂ → ℂ) (h : IsEntireFiniteOrderInStrips E) (h' : IsEntireFiniteOrderInStrips E') : IsEntireFiniteOrderInStrips fun s => E s * E' s := finiteOrder_mul E E' h h'

theorem finiteOrder_pow (n : ℕ) : IsEntireFiniteOrderInStrips fun s => s ^ n := by
  induction n with
  | zero => simpa using finiteOrder_const 1
  | succ n ih => simpa [pow_succ] using finiteOrder_fun_mul _ _ ih finiteOrder_id

theorem finiteOrder_polynomial_eval (p : ℂ[X]) : IsEntireFiniteOrderInStrips fun s => p.eval s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using finiteOrder_add _ _ hp hq
  | monomial n a => simpa [eval_monomial] using finiteOrder_fun_mul _ _ (finiteOrder_const a) (finiteOrder_pow n)

theorem finiteOrder_comp_neg (E : ℂ → ℂ) (h : IsEntireFiniteOrderInStrips E) : IsEntireFiniteOrderInStrips fun s => E (-s) := by
  refine ⟨h.1.comp differentiable_neg, fun A => ?_⟩
  obtain ⟨C, ρ, hC⟩ := h.2 A
  refine ⟨C, ρ, fun s hs => ?_⟩
  simpa using hC (-s) (by simpa using hs)

theorem finiteOrder_inv_GammaR (h : DirichletAnalysis.GammaRealInverseBound) : IsEntireFiniteOrderInStrips fun s => (Gammaℝ s)⁻¹ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨differentiable_Gammaℝ_inv, fun _ => ⟨Real.exp (|C| * |C| ^ (2 : ℝ)), 2 + 1, fun s _ => ?_⟩⟩
  rw [← Real.exp_add]
  refine (hC s).trans (Real.exp_le_exp.2 ?_)
  have hx : (0 : ℝ) < 1 + ‖s‖ := by linarith [norm_nonneg s]
  have := aux |C| 2 (1 + ‖s‖) (abs_nonneg _) (by norm_num) hx
  rw [Real.rpow_two] at this
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (1 + ‖s‖))]

theorem ginv (z : ℂ) : (Gammaℝ z)⁻¹ = z / (2 * Real.pi) * (Gammaℝ (z + 2))⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, Gammaℝ_def, Gamma_zero]
  rw [Gammaℝ_add_two hz]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hG : Gammaℝ z = 0
  · simp [hG]
  field_simp

def HasPolynomialFactorisation (F : ℂ → ℂ) : Prop := ∃ c : ℝ, ∀ R : ℝ, ∃ (p : ℂ[X]) (f : ℂ → ℂ), p ≠ 0 ∧ IsEntireFiniteOrderInStrips f ∧ (∀ s, F s = p.eval s * f s) ∧
  (∀ s, p.eval s = 0 → s.re ≤ c) ∧ ∀ s, f s = 0 → s.re ≤ R

theorem lt_const (c : ℂ) (hc : c ≠ 0) : HasPolynomialFactorisation fun _ => c :=
  ⟨0, fun _ => ⟨1, fun _ => c, one_ne_zero, finiteOrder_const c, by simp, by simp, fun _ h => absurd h hc⟩⟩

theorem lt_mul (F G : ℂ → ℂ) (hF : HasPolynomialFactorisation F) (hG : HasPolynomialFactorisation G) : HasPolynomialFactorisation fun s => F s * G s := by
  obtain ⟨c, hF⟩ := hF
  obtain ⟨c', hG⟩ := hG
  refine ⟨max c c', fun R => ?_⟩
  obtain ⟨p, f, h1, h2, h3, h4, h5⟩ := hF R
  obtain ⟨p', f', h1', h2', h3', h4', h5'⟩ := hG R
  refine ⟨p * p', fun s => f s * f' s, mul_ne_zero h1 h1', finiteOrder_fun_mul _ _ h2 h2', fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · show F s * G s = eval s (p * p') * (f s * f' s)
    rw [h3, h3', eval_mul]; ring
  · rw [eval_mul] at hs
    rcases mul_eq_zero.1 hs with h | h
    · exact (h4 s h).trans (le_max_left _ _)
    · exact (h4' s h).trans (le_max_right _ _)
  · rcases mul_eq_zero.1 hs with h | h
    · exact h5 s h
    · exact h5' s h

theorem lt_prod {ι : Type} (L : Multiset ι) (h : ι → ℂ → ℂ) (hh : ∀ x, HasPolynomialFactorisation (h x)) : HasPolynomialFactorisation fun s => (L.map fun x => h x s).prod := by
  induction L using Multiset.induction_on with
  | empty => simpa using lt_const 1 one_ne_zero
  | cons a L ih => simpa using lt_mul _ _ (hh a) ih

theorem inv_Gamma_real_eq_polynomial_mul_shift (a : ℂ) (m : ℕ) : ∃ p : ℂ[X], p ≠ 0 ∧ (∀ s, (Gammaℝ (s + a))⁻¹ = p.eval s * (Gammaℝ (s + a + 2 * m))⁻¹) ∧
    ∀ s, p.eval s = 0 → s.re ≤ -a.re := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨p, h1, h2, h3⟩ := ih
    have hpi : (2 * Real.pi : ℂ)⁻¹ ≠ 0 := by
      apply inv_ne_zero; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    refine ⟨p * (C (2 * Real.pi : ℂ)⁻¹ * (X + C (a + 2 * m))), mul_ne_zero h1 (mul_ne_zero (by simp) (X_add_C_ne_zero _)),
      fun s => ?_, fun s hs => ?_⟩
    · rw [h2, ginv (s + a + 2 * m)]
      simp only [eval_mul, eval_C, eval_add, eval_X]
      have : s + a + 2 * (m : ℂ) + 2 = s + a + 2 * ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; ring
    · simp only [eval_mul, eval_C, eval_add, eval_X, mul_eq_zero, hpi, false_or] at hs
      rcases hs with h | h
      · exact h3 s h
      · have := congrArg Complex.re h
        simp at this
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith

theorem lt_gam (hg : DirichletAnalysis.GammaRealInverseBound) (a : ℂ) : HasPolynomialFactorisation fun s => (Gammaℝ (s + a))⁻¹ := by
  refine ⟨-a.re, fun R => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (-a.re - R)
  obtain ⟨p, h1, h2, h3⟩ := inv_Gamma_real_eq_polynomial_mul_shift a m
  refine ⟨p, fun s => (Gammaℝ (s + a + 2 * m))⁻¹, h1, ?_, h2, h3, fun s hs => ?_⟩
  · simpa [add_assoc] using finiteOrder_comp_add_const _ (a + 2 * m) (finiteOrder_inv_GammaR hg)
  · by_contra hR
    push Not at hR
    refine Gammaℝ_ne_zero_of_re_pos ?_ (inv_eq_zero.1 hs)
    simp
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

end GeneralLinearForms.Proofs₂.GammaFactorReduction
