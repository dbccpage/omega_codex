import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.InductionStep
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
open Complex Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AsaiFamilyMasses

theorem pow_mul_exp_le_gaussian_majorant (k : ℕ) (c : ℝ) (hc : 0 ≤ c) (τ : ℝ) :
    (1 + |τ|) ^ k * Real.exp (-τ ^ 2 + c * |τ|) ≤ k.factorial * Real.exp (2 + c ^ 2) * Real.exp (-(1 / 2) * τ ^ 2) := by
  have h0 : 0 ≤ 1 + |τ| := by positivity
  have h1 : (1 + |τ|) ^ k ≤ k.factorial * Real.exp (1 + |τ|) := by
    have := Real.pow_div_factorial_le_exp _ h0 k
    rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos : (0:ℝ) < k.factorial)] at this
    linarith
  have h2 : Real.exp (1 + |τ|) ≤ Real.exp (2 + τ ^ 2 / 4) := by
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (|τ| / 2 - 1), sq_abs τ]
  have h3 : Real.exp (-τ ^ 2 + c * |τ|) ≤ Real.exp (c ^ 2 - 3 * τ ^ 2 / 4) := by
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (c - |τ| / 2), sq_abs τ]
  calc (1 + |τ|) ^ k * Real.exp (-τ ^ 2 + c * |τ|) ≤ (k.factorial * Real.exp (2 + τ ^ 2 / 4)) * Real.exp (c ^ 2 - 3 * τ ^ 2 / 4) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = k.factorial * Real.exp (2 + c ^ 2) * Real.exp (-(1 / 2) * τ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf

theorem gauss_int : Integrable fun τ : ℝ => Real.exp (-(1 / 2) * τ ^ 2) :=
  integrable_exp_neg_mul_sq (by norm_num)

theorem norm_prod_prod_le_prod_pow {m : ℕ} (f : Fin m → Fin m → ℂ) (q : Fin m → ℝ) (hq : ∀ a, 0 ≤ q a) (h : ∀ a b, ‖f a b‖ ≤ q a * q b) :
    ‖∏ a, ∏ b, f a b‖ ≤ ∏ a, q a ^ (2 * m) := by
  rw [norm_prod]
  calc ∏ a, ‖∏ b, f a b‖ ≤ ∏ a, ∏ b, (q a * q b) := by
        refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => h a b
    _ = ∏ a, q a ^ (2 * m) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        ring

def GaussianMajorantConstant (m : ℕ) (B : ℝ) (xa : ℂ) : ℝ :=
  (2 * (B + 1)) ^ (4 * m) * Real.exp (B ^ 2 + ‖xa‖ * B) * (4 * m).factorial * Real.exp (2 + ‖xa‖ ^ 2)

theorem norm_gaussian_mul_prod_le_gaussianMajorant {m : ℕ} {α : Type} [DecidableEq α] (x : Fin m → ℂ) (π : Fin m → α) (B : ℝ) (hB : 1 ≤ B) (t : Fin m → ℝ) :
    ‖g0 x (line B t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line B t a - line B t b else 1)‖ ≤
      ∏ a, (GaussianMajorantConstant m B (x a) * Real.exp (-(1 / 2) * t a ^ 2)) := by
  set q : Fin m → ℝ := fun a => 2 * (B + 1) * (1 + |t a|) with hq
  have hq0 : ∀ a, 1 ≤ q a := fun a => by
    simp only [hq]; nlinarith [abs_nonneg (t a)]
  have hu : ∀ a, ‖line B t a‖ ≤ (B + 1) * (1 + |t a|) := fun a => by
    simp only [line]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0:ℝ) < B)]
    nlinarith [abs_nonneg (t a)]
  have hpair : ∀ a b, ‖line B t a‖ + ‖line B t b‖ ≤ q a * q b := fun a b => by
    have h1 := hu a; have h2 := hu b
    have hX : 1 ≤ (B + 1) * (1 + |t a|) := by nlinarith [abs_nonneg (t a)]
    have hY : 1 ≤ (B + 1) * (1 + |t b|) := by nlinarith [abs_nonneg (t b)]
    have e : q a * q b = 4 * (((B + 1) * (1 + |t a|)) * ((B + 1) * (1 + |t b|))) := by simp only [hq]; ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 hY)]
  have hP1 := norm_prod_prod_le_prod_pow (fun a b => if a ≤ b then line B t a + line B t b else 1) q (fun a => by linarith [hq0 a])
    (fun a b => by
      split_ifs
      · exact (norm_add_le _ _).trans (hpair a b)
      · simp only [norm_one]; nlinarith [hq0 a, hq0 b])
  have hP2 := norm_prod_prod_le_prod_pow (fun a b => if a ≠ b ∧ π a = π b then line B t a - line B t b else 1) q (fun a => by linarith [hq0 a])
    (fun a b => by
      split_ifs
      · exact (norm_sub_le _ _).trans (hpair a b)
      · simp only [norm_one]; nlinarith [hq0 a, hq0 b])
  have hE : ‖exp (∑ a, (line B t a ^ 2 + x a * line B t a))‖ ≤
      ∏ a, (Real.exp (B ^ 2 + ‖x a‖ * B) * Real.exp (-t a ^ 2 + ‖x a‖ * |t a|)) := by
    rw [Complex.exp_sum, norm_prod]
    refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [line, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, pow_two, add_im,
      mul_im, zero_add, one_mul, mul_one, zero_mul, sub_self]
    have hx1 : (x a).re * B ≤ ‖x a‖ * B := mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (by linarith)
    have hx2 : -((x a).im * t a) ≤ ‖x a‖ * |t a| := by
      have : |(x a).im * t a| ≤ ‖x a‖ * |t a| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)
      linarith [neg_abs_le ((x a).im * t a)]
    nlinarith
  unfold g0
  rw [norm_mul, norm_mul]
  calc ‖∏ a, ∏ b, (if a ≤ b then line B t a + line B t b else 1)‖ * ‖exp (∑ a, (line B t a ^ 2 + x a * line B t a))‖ *
        ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line B t a - line B t b else 1)‖
      ≤ (∏ a, q a ^ (2 * m)) * (∏ a, (Real.exp (B ^ 2 + ‖x a‖ * B) * Real.exp (-t a ^ 2 + ‖x a‖ * |t a|))) *
          (∏ a, q a ^ (2 * m)) := by
        gcongr
    _ = ∏ a, ((2 * (B + 1)) ^ (4 * m) * Real.exp (B ^ 2 + ‖x a‖ * B) *
          ((1 + |t a|) ^ (4 * m) * Real.exp (-t a ^ 2 + ‖x a‖ * |t a|))) := by
        rw [mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        simp only [hq, mul_pow]; ring
    _ ≤ ∏ a, (GaussianMajorantConstant m B (x a) * Real.exp (-(1 / 2) * t a ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
        have := pow_mul_exp_le_gaussian_majorant (4 * m) ‖x a‖ (norm_nonneg _) (t a)
        unfold GaussianMajorantConstant
        calc (2 * (B + 1)) ^ (4 * m) * Real.exp (B ^ 2 + ‖x a‖ * B) *
              ((1 + |t a|) ^ (4 * m) * Real.exp (-t a ^ 2 + ‖x a‖ * |t a|))
            ≤ (2 * (B + 1)) ^ (4 * m) * Real.exp (B ^ 2 + ‖x a‖ * B) *
              ((4 * m).factorial * Real.exp (2 + ‖x a‖ ^ 2) * Real.exp (-(1 / 2) * t a ^ 2)) := by gcongr
          _ = _ := by ring

end ArtinGaloisProofs.MeanTailBound
