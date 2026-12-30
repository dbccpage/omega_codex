import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.TruncatedSeries
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem gauss1 (N : ℕ) (c A : ℝ) :
    Integrable (fun s : ℝ => (3 + |s|) ^ N * Real.exp (c + A * |s| - s ^ 2)) := by
  have hg : Integrable (fun s : ℝ => (N.factorial * Real.exp (3 + c + (A + 1) ^ 2 / 2)) * Real.exp (-(1 / 2) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  have h0 : 0 ≤ 3 + |s| := by positivity
  have h1 : (3 + |s|) ^ N ≤ N.factorial * Real.exp (3 + |s|) := by
    have := Real.pow_div_factorial_le_exp _ h0 N
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : (A + 1) * |s| ≤ (A + 1) ^ 2 / 2 + s ^ 2 / 2 := by
    have := sq_nonneg (A + 1 - |s|)
    have e : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (3 + |s|) ^ N * Real.exp (c + A * |s| - s ^ 2)
      ≤ (N.factorial * Real.exp (3 + |s|)) * Real.exp (c + A * |s| - s ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = N.factorial * Real.exp (3 + c + (A + 1) * |s| - s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ N.factorial * Real.exp (3 + c + (A + 1) ^ 2 / 2 + -(1 / 2) * s ^ 2) := by
        gcongr; linarith
    _ = _ := by rw [Real.exp_add]; ring

theorem norm_line_add {m : ℕ} (t : Fin m → ℝ) (a b : Fin m) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    ‖line 2 t a + ε * line 2 t b‖ ≤ (3 + |t a|) * (3 + |t b|) := by
  have ha : ‖line 2 t a‖ ≤ 2 + |t a| := by
    unfold line
    calc ‖((2 : ℝ) : ℂ) + (t a : ℂ) * I‖ ≤ ‖((2 : ℝ) : ℂ)‖ + ‖(t a : ℂ) * I‖ := norm_add_le _ _
      _ = 2 + |t a| := by simp
  have hb : ‖line 2 t b‖ ≤ 2 + |t b| := by
    unfold line
    calc ‖((2 : ℝ) : ℂ) + (t b : ℂ) * I‖ ≤ ‖((2 : ℝ) : ℂ)‖ + ‖(t b : ℂ) * I‖ := norm_add_le _ _
      _ = 2 + |t b| := by simp
  have hε' : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  calc ‖line 2 t a + ε * line 2 t b‖ ≤ ‖line 2 t a‖ + ‖ε‖ * ‖line 2 t b‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ (2 + |t a|) + 1 * (2 + |t b|) := by rw [hε']; gcongr
    _ ≤ _ := by have := abs_nonneg (t a); have := abs_nonneg (t b); nlinarith

end ArtinGaloisProofs.a12_s12
