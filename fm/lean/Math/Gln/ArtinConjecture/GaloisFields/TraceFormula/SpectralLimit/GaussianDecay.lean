import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.CutoffWeights
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.DoubleProductBound
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem re_sq_add (x z : ℂ) (B : ℝ) (h : |z.re| ≤ B) :
    (z ^ 2 + x * z).re ≤ B ^ 2 + ‖x‖ * B + ‖x‖ * |z.im| - z.im ^ 2 := by
  have e : (z ^ 2 + x * z).re = z.re ^ 2 - z.im ^ 2 + (x.re * z.re - x.im * z.im) := by
    simp [sq, Complex.mul_re]
  rw [e]
  have h1 : z.re ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg z.re, sq_abs z.re]
  have h2 : x.re * z.re ≤ ‖x‖ * B := by
    calc x.re * z.re ≤ |x.re| * |z.re| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ‖x‖ * B := mul_le_mul (Complex.abs_re_le_norm x) h (abs_nonneg _) (norm_nonneg _)
  have h3 : -(x.im * z.im) ≤ ‖x‖ * |z.im| := by
    calc -(x.im * z.im) ≤ |x.im| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
      _ ≤ ‖x‖ * |z.im| := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm x) (abs_nonneg _)
  linarith

theorem g0_bound {m : ℕ} (x : Fin m → ℂ) (B : ℝ) (hB : 0 ≤ B) (D : ℕ) : ∃ K, 0 ≤ K ∧
    ∀ (d : Fin m → Fin m → ℂ) (u : Fin m → ℂ), (∀ a b, ‖d a b‖ ≤ (1 + ‖u a‖) * (1 + ‖u b‖)) →
      (∀ a, |(u a).re| ≤ B) →
      ‖g0 x u‖ * ‖∏ a, ∏ b, d a b‖ * ∏ a, (1 + |(u a).im|) ^ D ≤ K * ∏ a, Real.exp (-(u a).im ^ 2 / 2) := by
  have hC : ∀ a, ∃ C > (0 : ℝ), ∀ t : ℝ, (1 + B + |t|) ^ (4 * m + D) * Real.exp (‖x a‖ * |t| - t ^ 2) ≤
      C * Real.exp (-t ^ 2 / 2) := fun a => poly_gauss (4 * m + D) ‖x a‖ B (norm_nonneg _) hB
  choose C hC0 hC using hC
  refine ⟨∏ a, (C a * Real.exp (B ^ 2 + ‖x a‖ * B)), by
    exact Finset.prod_nonneg fun a _ => by have := hC0 a; positivity, fun d u hd hu => ?_⟩
  have hg0 : ‖g0 x u‖ ≤ (∏ a, (1 + ‖u a‖) ^ (2 * m)) * ∏ a, Real.exp ((u a ^ 2 + x a * u a).re) := by
    unfold g0
    rw [norm_mul, Complex.norm_exp, Complex.re_sum, Real.exp_sum]
    refine mul_le_mul_of_nonneg_right (norm_prod_prod_le_prod_one_add_norm_pow _ u fun a b => ?_) (by positivity)
    split_ifs
    · exact fac_add _ _
    · exact fac_one _ _
  have hd' := norm_prod_prod_le_prod_one_add_norm_pow d u hd
  have hper : ∀ a, (1 + ‖u a‖) ^ (2 * m) * (1 + ‖u a‖) ^ (2 * m) * Real.exp ((u a ^ 2 + x a * u a).re) *
      (1 + |(u a).im|) ^ D ≤ C a * Real.exp (B ^ 2 + ‖x a‖ * B) * Real.exp (-(u a).im ^ 2 / 2) := by
    intro a
    have h1 := norm_le_re_im (u a) B (hu a)
    have h2 : 1 + |(u a).im| ≤ 1 + B + |(u a).im| := by linarith
    have h3 := re_sq_add (x a) (u a) B (hu a)
    have e1 : (1 + ‖u a‖) ^ (2 * m) * (1 + ‖u a‖) ^ (2 * m) * (1 + |(u a).im|) ^ D ≤
        (1 + B + |(u a).im|) ^ (4 * m + D) := by
      rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (pow_le_pow_left₀ (by positivity) h2 _)
        (by positivity) (by positivity)
    have e2 : Real.exp ((u a ^ 2 + x a * u a).re) ≤
        Real.exp (B ^ 2 + ‖x a‖ * B) * Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (1 + ‖u a‖) ^ (2 * m) * (1 + ‖u a‖) ^ (2 * m) * Real.exp ((u a ^ 2 + x a * u a).re) * (1 + |(u a).im|) ^ D
        = ((1 + ‖u a‖) ^ (2 * m) * (1 + ‖u a‖) ^ (2 * m) * (1 + |(u a).im|) ^ D) *
          Real.exp ((u a ^ 2 + x a * u a).re) := by ring
      _ ≤ (1 + B + |(u a).im|) ^ (4 * m + D) *
          (Real.exp (B ^ 2 + ‖x a‖ * B) * Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2)) :=
          mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)
      _ = Real.exp (B ^ 2 + ‖x a‖ * B) *
          ((1 + B + |(u a).im|) ^ (4 * m + D) * Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2)) := by ring
      _ ≤ Real.exp (B ^ 2 + ‖x a‖ * B) * (C a * Real.exp (-(u a).im ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hC a (u a).im) (Real.exp_pos _).le
      _ = _ := by ring
  calc ‖g0 x u‖ * ‖∏ a, ∏ b, d a b‖ * ∏ a, (1 + |(u a).im|) ^ D
      ≤ ((∏ a, (1 + ‖u a‖) ^ (2 * m)) * ∏ a, Real.exp ((u a ^ 2 + x a * u a).re)) *
        (∏ a, (1 + ‖u a‖) ^ (2 * m)) * ∏ a, (1 + |(u a).im|) ^ D := by
        gcongr
    _ = ∏ a, ((1 + ‖u a‖) ^ (2 * m) * (1 + ‖u a‖) ^ (2 * m) * Real.exp ((u a ^ 2 + x a * u a).re) *
        (1 + |(u a).im|) ^ D) := by
        simp only [Finset.prod_mul_distrib]; ring
    _ ≤ ∏ a, (C a * Real.exp (B ^ 2 + ‖x a‖ * B) * Real.exp (-(u a).im ^ 2 / 2)) :=
        Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => hper a
    _ = _ := by rw [Finset.prod_mul_distrib]

end ArtinGaloisProofs.SpectralSideMean
