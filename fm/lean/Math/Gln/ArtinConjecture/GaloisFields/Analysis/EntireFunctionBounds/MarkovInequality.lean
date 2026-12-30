import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
set_option autoImplicit false
open MeasureTheory Set

namespace ArtinGaloisProofs.e_approx

noncomputable def phi (x : ℝ) : ℝ := Set.indicator (Set.Icc (-1) 1) (fun x => -Real.log x) x

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  unfold phi
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx, neg_nonneg, ← Real.log_abs]
    exact Real.log_nonpos (abs_nonneg x) (abs_le.2 hx)
  · rw [Set.indicator_of_notMem hx]

lemma phi_integrable : Integrable phi := by
  unfold phi
  rw [integrable_indicator_iff measurableSet_Icc]
  have h := (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).neg
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at h
  exact h

lemma integral_phi : ∫ x, phi x = 2 := by
  unfold phi
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_neg, integral_log]
  norm_num

lemma log_ge_neg_phi (t : ℝ) (u : ℂ) (h : t ≠ u.im) :
    -phi (t - u.im) ≤ Real.log ‖(t : ℂ) * Complex.I - u‖ := by
  have hb : |t - u.im| ≤ ‖(t : ℂ) * Complex.I - u‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) * Complex.I - u)
    simpa using this
  have hpos : 0 < |t - u.im| := abs_pos.2 (sub_ne_zero.2 h)
  unfold phi
  by_cases hx : t - u.im ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx, neg_neg, ← Real.log_abs]
    exact Real.log_le_log hpos hb
  · rw [Set.indicator_of_notMem hx, neg_zero]
    apply Real.log_nonneg
    have : 1 < |t - u.im| := by
      by_contra hc
      push Not at hc
      exact hx (abs_le.1 hc)
    linarith

lemma integrable_G (s : Finset ℂ) (D : ℂ → ℝ) :
    Integrable (fun t : ℝ => ∑ u ∈ s, D u * phi (t - u.im)) := by
  apply integrable_finsetSum
  intro u _
  exact (phi_integrable.comp_sub_right u.im).const_mul (D u)

theorem markov (s : Finset ℂ) (D : ℂ → ℝ) (hD : ∀ u, 0 ≤ D u) (lam : ℝ) (hlam : 0 < lam) :
    volume ({t : ℝ | lam ≤ ∑ u ∈ s, D u * phi (t - u.im)} ∩ Set.Icc (-1) 1) ≤
      ENNReal.ofReal (2 * (∑ u ∈ s, D u) / lam) := by
  set G : ℝ → ℝ := fun t => ∑ u ∈ s, D u * phi (t - u.im) with hG
  have hGn : ∀ t, 0 ≤ G t := fun t =>
    Finset.sum_nonneg (fun u _ => mul_nonneg (hD u) (phi_nonneg _))
  have hGi : Integrable G := integrable_G s D
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc (-1 : ℝ) 1))
    (Filter.Eventually.of_forall hGn) hGi.integrableOn lam
  have hle : ∫ t in Set.Icc (-1 : ℝ) 1, G t ≤ ∫ t, G t :=
    setIntegral_le_integral hGi (Filter.Eventually.of_forall hGn)
  have hint : ∫ t, G t = 2 * ∑ u ∈ s, D u := by
    rw [hG, integral_finsetSum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [integral_const_mul, integral_sub_right_eq_self (fun x => phi x) u.im, integral_phi]
      ring
    · intro u _
      exact (phi_integrable.comp_sub_right u.im).const_mul (D u)
  rw [Measure.real, Measure.restrict_apply' measurableSet_Icc] at hmk
  have hfin : volume ({x | lam ≤ G x} ∩ Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := (-1 : ℝ)) (b := 1)).ne
    exact measure_mono Set.inter_subset_right
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hlam]
  linarith

end ArtinGaloisProofs.e_approx
