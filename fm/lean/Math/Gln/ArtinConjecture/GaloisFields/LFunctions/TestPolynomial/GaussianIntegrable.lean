import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.LineNorm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem norm_prod_prod_le_prod_pow_two_mul {m : ℕ} (f : Fin m → Fin m → ℂ) (w : Fin m → ℝ) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ a b, ‖f a b‖ ≤ w a * w b) : ‖∏ a, ∏ b, f a b‖ ≤ ∏ a, w a ^ (2 * m) := by
  rw [norm_prod]
  calc ∏ a, ‖∏ b, f a b‖ = ∏ a, ∏ b, ‖f a b‖ := by simp_rw [norm_prod]
    _ ≤ ∏ a, ∏ b, (w a * w b) := by
        refine Finset.prod_le_prod₀ (fun a _ => Finset.prod_nonneg fun b _ => norm_nonneg _) fun a _ => ?_
        exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => h a b
    _ = ∏ a, w a ^ (2 * m) := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow, ← pow_add, ← Finset.prod_pow]
        congr 1; funext a; ring_nf

theorem g0_line_bound {m : ℕ} {α : Type} [DecidableEq α] (π : Fin m → α) (x : Fin m → ℂ) (t : Fin m → ℝ) :
    ‖g0 x (line 2 t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)‖ ≤
      ∏ a, ((3 + |t a|) ^ (4 * m) * Real.exp (4 + 2 * (x a).re + ‖x a‖ * |t a| - t a ^ 2)) := by
  have hw : ∀ a, (0 : ℝ) ≤ 3 + |t a| := fun a => by positivity
  have one_le : ∀ a b, (1 : ℝ) ≤ (3 + |t a|) * (3 + |t b|) := fun a b => by
    have := abs_nonneg (t a); have := abs_nonneg (t b); nlinarith
  have h1 := norm_prod_prod_le_prod_pow_two_mul (fun a b => if a ≤ b then line 2 t a + line 2 t b else 1) _ hw fun a b => by
    split_ifs
    · simpa using norm_line_add t a b 1 (Or.inl rfl)
    · simpa using one_le a b
  have h2 := norm_prod_prod_le_prod_pow_two_mul (fun a b => if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1) _ hw fun a b => by
    split_ifs
    · have := norm_line_add t a b (-1) (Or.inr rfl)
      rwa [neg_one_mul, ← sub_eq_add_neg] at this
    · simpa using one_le a b
  have h3 : ‖exp (∑ a, (line 2 t a ^ 2 + x a * line 2 t a))‖ ≤
      ∏ a, Real.exp (4 + 2 * (x a).re + ‖x a‖ * |t a| - t a ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : (line 2 t a ^ 2 + x a * line 2 t a).re = 4 - t a ^ 2 + 2 * (x a).re - (x a).im * t a := by
      simp [line, pow_two]; ring
    rw [e]
    have : -((x a).im * t a) ≤ ‖x a‖ * |t a| := by
      calc -((x a).im * t a) ≤ |(x a).im * t a| := neg_le_abs _
        _ = |(x a).im| * |t a| := abs_mul _ _
        _ ≤ ‖x a‖ * |t a| := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)
    linarith
  unfold g0
  rw [norm_mul, norm_mul]
  calc _ ≤ (∏ a, (3 + |t a|) ^ (2 * m)) * (∏ a, Real.exp (4 + 2 * (x a).re + ‖x a‖ * |t a| - t a ^ 2)) *
        (∏ a, (3 + |t a|) ^ (2 * m)) := by gcongr
    _ = _ := by
        rw [mul_comm _ (∏ a, (3 + |t a|) ^ (2 * m)), ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        congr 1; funext a; ring

theorem F1_int {m : ℕ} {α : Type} [DecidableEq α] (π : Fin m → α) (x : Fin m → ℂ) :
    Integrable (fun t : Fin m → ℝ => g0 x (line 2 t) *
      ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)) := by
  have hI : Integrable (fun t : Fin m → ℝ => ∏ a, ((fun a (s : ℝ) => (3 + |s|) ^ (4 * m) *
      Real.exp (4 + 2 * (x a).re + ‖x a‖ * |s| - s ^ 2)) a (t a))) (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod fun a => gauss1 (4 * m) _ _
  refine hI.mono' ?_ (Eventually.of_forall fun t => g0_line_bound π x t)
  refine Continuous.aestronglyMeasurable ?_
  unfold g0 line
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · exact continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => by
      split_ifs <;> fun_prop
  · fun_prop
  · exact continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => by
      split_ifs <;> fun_prop

end ArtinGaloisProofs.a12_s12
