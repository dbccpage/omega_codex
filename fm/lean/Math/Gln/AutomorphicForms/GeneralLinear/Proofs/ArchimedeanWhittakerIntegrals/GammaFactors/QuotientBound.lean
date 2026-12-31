import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.GammaFactors.GammaRatioEstimate

open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaQuotientBound
open GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : GammaQuotientPolynomialGrowth := by
  intro a b σ₁ σ₂
  obtain ⟨C, N, hC, h⟩ := key (3 + 2 * (|σ₁| + |σ₂|) + ‖a‖ + ‖b‖)
  refine ⟨C * 2 ^ N, N, fun s h1 h2 h3 => ?_⟩
  have hs : |s.re| ≤ |σ₁| + |σ₂| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le σ₁, abs_nonneg σ₂]
    · linarith [le_abs_self σ₂, abs_nonneg σ₁]
  set u : ℂ := conj (1 - s - a) with hu
  set v : ℂ := 2 * (s.re : ℂ) + b + conj a - 1 with hv
  have huv : u + v = s + b := by
    apply Complex.ext <;> simp [hu, hv] <;> ring
  have hre : u.re = 1 - s.re - a.re := by simp [hu]
  have him : u.im = s.im + a.im := by simp [hu]
  have hG : ‖Gamma (1 - s - a)‖ = ‖Gamma u‖ := by
    rw [hu, Gamma_conj, Complex.norm_conj]
  have ha := abs_re_le_norm a
  have ha' := abs_im_le_norm a
  have k1 : |u.re| ≤ 3 + 2 * (|σ₁| + |σ₂|) + ‖a‖ + ‖b‖ := by
    rw [hre, abs_le]
    have := abs_le.1 hs
    have := abs_le.1 ha
    constructor <;> linarith [norm_nonneg b, abs_nonneg σ₁, abs_nonneg σ₂]
  have k2 : ‖v‖ ≤ 3 + 2 * (|σ₁| + |σ₂|) + ‖a‖ + ‖b‖ := by
    have e1 : ‖v‖ ≤ ‖2 * (s.re : ℂ)‖ + ‖b‖ + ‖conj a‖ + ‖(1 : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    rw [norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs] at e1
    simp at e1
    linarith
  have k3 : 1 ≤ |u.im| := by
    rw [him]
    have := abs_sub_abs_le_abs_sub s.im (-a.im)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have k4 : |u.im| ≤ 2 * |s.im| := by
    rw [him]
    have := abs_add_le s.im a.im
    linarith
  have := h u v k1 k2 k3
  rw [huv, norm_mul, ← hG, ← norm_mul] at this
  refine this.trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) k4 _) hC

end GeneralLinearForms.Proofs₂.GammaQuotientBound
