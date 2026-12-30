import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open MeasureTheory ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma four_pt (c h : ℂ) (x : ℝ) (hh : ‖h‖ ≤ x) :
    ‖c + h‖ ^ 4 ≤ (‖c‖ ^ 2 + 4 * x ^ 2) ^ 2 + 4 * ‖c‖ ^ 2 * (c * conj h).re := by
  have hx : 0 ≤ x := (norm_nonneg _).trans hh
  have e : ‖c + h‖ ^ 2 = ‖c‖ ^ 2 + 2 * (c * conj h).re + ‖h‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]; ring
  have hr : |(c * conj h).re| ≤ ‖c‖ * ‖h‖ := by
    have := Complex.abs_re_le_norm (c * conj h)
    rwa [norm_mul, Complex.norm_conj] at this
  have hr1 := (abs_le.1 hr).1
  have hr2 := (abs_le.1 hr).2
  have hs := norm_nonneg c
  have hb := norm_nonneg h
  have h4 : ‖c + h‖ ^ 4 = (‖c + h‖ ^ 2) ^ 2 := by ring
  rw [h4, e]
  set r := (c * conj h).re
  set s := ‖c‖
  set b := ‖h‖
  have hsb : s * b ≤ s * x := mul_le_mul_of_nonneg_left hh hs
  have hbb : b ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hb hh 2
  have hr3 : r ^ 2 ≤ s ^ 2 * x ^ 2 := by
    have : |r| ≤ s * x := hr.trans hsb
    have := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    nlinarith
  have hrb : r * b ^ 2 ≤ s * x * x ^ 2 := by
    have : r ≤ s * x := hr2.trans hsb
    calc r * b ^ 2 ≤ s * x * b ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ ≤ s * x * x ^ 2 := mul_le_mul_of_nonneg_left hbb (mul_nonneg hs hx)
  have hb4 : (b ^ 2) ^ 2 ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hbb 2
  have hsb2 : s ^ 2 * b ^ 2 ≤ s ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hbb (sq_nonneg _)
  nlinarith [sq_nonneg (s * x - x ^ 2), mul_nonneg hs hx]

lemma four_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℂ) (h : Ω → ℂ) (x : ℝ) (hm : AEStronglyMeasurable h μ) (hb : ∀ ω, ‖h ω‖ ≤ x)
    (h0 : ∫ ω, h ω ∂μ = 0) : ∫ ω, ‖c + h ω‖ ^ 4 ∂μ ≤ (‖c‖ ^ 2 + 4 * x ^ 2) ^ 2 := by
  have hi : Integrable h μ := Integrable.of_bound hm x (Filter.Eventually.of_forall hb)
  have hci : Integrable (fun ω => c * conj (h ω)) μ := by
    refine Integrable.of_bound ((continuous_const.mul Complex.continuous_conj).comp_aestronglyMeasurable hm) (‖c‖ * x) (Filter.Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)
  have hri : Integrable (fun ω => (c * conj (h ω)).re) μ := hci.re
  have hL : Integrable (fun ω => ‖c + h ω‖ ^ 4) μ := by
    refine Integrable.of_bound ((continuous_const.add continuous_id).norm.pow 4 |>.comp_aestronglyMeasurable hm) ((‖c‖ + x) ^ 4) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith [hb ω])) 4
  have hR : Integrable (fun ω => (‖c‖ ^ 2 + 4 * x ^ 2) ^ 2 + 4 * ‖c‖ ^ 2 * (c * conj (h ω)).re) μ :=
    (integrable_const _).add (hri.const_mul _)
  calc ∫ ω, ‖c + h ω‖ ^ 4 ∂μ ≤ ∫ ω, ((‖c‖ ^ 2 + 4 * x ^ 2) ^ 2 + 4 * ‖c‖ ^ 2 * (c * conj (h ω)).re) ∂μ :=
        integral_mono hL hR fun ω => four_pt c (h ω) x (hb ω)
    _ = (‖c‖ ^ 2 + 4 * x ^ 2) ^ 2 := by
        rw [integral_add (integrable_const _) (hri.const_mul _), integral_const_mul, integral_const]
        have : ∫ ω, (c * conj (h ω)).re ∂μ = 0 := by
          have e1 := integral_re hci
          simp only [RCLike.re_to_complex] at e1
          rw [e1, integral_const_mul, integral_conj, h0]; simp
        rw [this]; simp

lemma two_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℂ) (h : Ω → ℂ) (M : ℝ) (hm : AEStronglyMeasurable h μ) (hb : ∀ ω, ‖h ω‖ ≤ M)
    (h0 : ∫ ω, h ω ∂μ = 0) : ∫ ω, ‖c + h ω‖ ^ 2 ∂μ = ‖c‖ ^ 2 + ∫ ω, ‖h ω‖ ^ 2 ∂μ := by
  have hi : Integrable h μ := Integrable.of_bound hm M (Filter.Eventually.of_forall hb)
  have hci : Integrable (fun ω => c * conj (h ω)) μ := by
    refine Integrable.of_bound ((continuous_const.mul Complex.continuous_conj).comp_aestronglyMeasurable hm) (‖c‖ * M) (Filter.Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)
  have hh2 : Integrable (fun ω => ‖h ω‖ ^ 2) μ := by
    refine Integrable.of_bound (hm.norm.pow 2) (M ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2
  have e : ∀ ω, ‖c + h ω‖ ^ 2 = ‖c‖ ^ 2 + 2 * (c * conj (h ω)).re + ‖h ω‖ ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]; ring
  simp only [e]
  have hr : ∫ ω, (c * conj (h ω)).re ∂μ = 0 := by
    have e1 := integral_re hci
    simp only [RCLike.re_to_complex] at e1
    rw [e1, integral_const_mul, integral_conj, h0]; simp
  have hre : Integrable (fun ω => (c * conj (h ω)).re) μ := hci.re
  have i1 : Integrable (fun ω => ‖c‖ ^ 2 + 2 * (c * conj (h ω)).re) μ :=
    (integrable_const _).add (hre.const_mul 2)
  rw [integral_add i1 hh2, integral_add (integrable_const _) (hre.const_mul 2), integral_const_mul, hr]
  simp

lemma local_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℂ) (h h' : Ω → ℂ) (M δ : ℝ) (hm : AEStronglyMeasurable h μ) (hb : ∀ ω, ‖h ω‖ ≤ M)
    (h0 : ∫ ω, h ω ∂μ = 0) (hm' : AEStronglyMeasurable h' μ) (h0' : ∫ ω, h' ω ∂μ = 0) (hδ : 0 ≤ δ)
    (hsup : ∀ ω, ‖h' ω‖ ≤ δ * Real.sqrt (∫ ω, ‖h ω‖ ^ 2 ∂μ)) :
    ∫ ω, ‖c + h' ω‖ ^ 4 ∂μ ≤ (1 + 4 * δ ^ 2) ^ 2 * (∫ ω, ‖c + h ω‖ ^ 2 ∂μ) ^ 2 := by
  set H := ∫ ω, ‖h ω‖ ^ 2 ∂μ
  have hH : 0 ≤ H := integral_nonneg fun ω => sq_nonneg _
  have h4 := four_moment μ c h' (δ * Real.sqrt H) hm' hsup h0'
  rw [two_moment μ c h M hm hb h0]
  have hs : (δ * Real.sqrt H) ^ 2 = δ ^ 2 * H := by rw [mul_pow, Real.sq_sqrt hH]
  rw [hs] at h4
  refine h4.trans ?_
  have hc := sq_nonneg ‖c‖
  have : ‖c‖ ^ 2 + 4 * (δ ^ 2 * H) ≤ (1 + 4 * δ ^ 2) * (‖c‖ ^ 2 + H) := by
    nlinarith [mul_nonneg (sq_nonneg δ) hc]
  calc (‖c‖ ^ 2 + 4 * (δ ^ 2 * H)) ^ 2 ≤ ((1 + 4 * δ ^ 2) * (‖c‖ ^ 2 + H)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) this 2
    _ = _ := by ring

lemma local_step_half {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℂ) (h h' : Ω → ℂ) (M δ : ℝ) (hm : AEStronglyMeasurable h μ) (hb : ∀ ω, ‖h ω‖ ≤ M)
    (h0 : ∫ ω, h ω ∂μ = 0) (hm' : AEStronglyMeasurable h' μ) (h0' : ∫ ω, h' ω ∂μ = 0) (hδ : 0 ≤ δ)
    (hδ2 : δ ≤ 1 / 2) (hsup : ∀ ω, ‖h' ω‖ ≤ δ * Real.sqrt (∫ ω, ‖h ω‖ ^ 2 ∂μ)) :
    ∫ ω, ‖c + h' ω‖ ^ 4 ∂μ ≤ (∫ ω, ‖c + h ω‖ ^ 2 ∂μ) ^ 2 := by
  set H := ∫ ω, ‖h ω‖ ^ 2 ∂μ
  have hH : 0 ≤ H := integral_nonneg fun ω => sq_nonneg _
  have h4 := four_moment μ c h' (δ * Real.sqrt H) hm' hsup h0'
  rw [two_moment μ c h M hm hb h0]
  have hs : (δ * Real.sqrt H) ^ 2 = δ ^ 2 * H := by rw [mul_pow, Real.sq_sqrt hH]
  rw [hs] at h4
  refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have : δ ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith
end ArtinGaloisProofs.FourthMomentBound
