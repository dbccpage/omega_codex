import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open Filter Complex MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantSlices

section pure
variable {X ι : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (L : X → ℝ) (hL : Measurable L)
  (A : ι → X → X) (T : ℝ → X → X) (hLA : ∀ γ g, L (A γ g) = L g) (hLT : ∀ t g, L (T t g) = L g + t)
  (hT : ∀ t (f : X → ℝ≥0∞), Measurable f → (∀ γ g, f (A γ g) = f g) → ∫⁻ g, f (T t g) ∂μ = ∫⁻ g, f g ∂μ)
include hL hLA hLT hT

theorem slice (Ψ : X × ℝ → ℝ≥0∞) (hΨ : Measurable Ψ) (hΨA : ∀ γ g x, Ψ (A γ g, x) = Ψ (g, x))
    (hΨT : ∀ t g x, Ψ (T t g, x) = Ψ (g, x)) :
    ∫⁻ g, Ψ (g, L g) ∂μ = ∫⁻ g in L ⁻¹' Set.Icc 0 1, (∫⁻ x, Ψ (g, x)) ∂μ := by
  set J : ℝ → ℝ≥0∞ := (Set.Icc (0:ℝ) 1).indicator 1 with hJ
  have hJm : Measurable J := measurable_one.indicator measurableSet_Icc
  have hJ1 : ∫⁻ x, J x = 1 := by rw [hJ, lintegral_indicator_one measurableSet_Icc]; simp
  have h1 : ∀ g, Ψ (g, L g) = ∫⁻ x, Ψ (g, L g) * J (x + L g) := by
    intro g
    rw [lintegral_const_mul _ (show Measurable fun x => J (x + L g) from hJm.comp (measurable_id.add_const _)),
      lintegral_add_right_eq_self J (L g), hJ1, mul_one]
  have m0 : Measurable fun g => Ψ (g, L g) := hΨ.comp (measurable_id.prodMk hL)
  calc ∫⁻ g, Ψ (g, L g) ∂μ = ∫⁻ g, (∫⁻ x, Ψ (g, L g) * J (x + L g)) ∂μ := lintegral_congr h1
    _ = ∫⁻ x, ∫⁻ g, Ψ (g, L g) * J (x + L g) ∂μ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (m0.comp measurable_fst).mul (hJm.comp (measurable_snd.add (hL.comp measurable_fst)))
    _ = ∫⁻ x, ∫⁻ g, Ψ (g, L g - x) * J (L g) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← hT (-x) (fun g => Ψ (g, L g) * J (x + L g)) (m0.mul (hJm.comp (hL.const_add x)))
          (fun γ g => by simp only [hLA, hΨA])]
        refine lintegral_congr fun g => ?_
        simp only [hLT, hΨT]
        rw [← sub_eq_add_neg, add_sub_cancel]
    _ = ∫⁻ g, (∫⁻ x, Ψ (g, L g - x) * J (L g)) ∂μ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (hΨ.comp (measurable_snd.prodMk ((hL.comp measurable_snd).sub measurable_fst))).mul
          (hJm.comp (hL.comp measurable_snd))
    _ = ∫⁻ g, (L ⁻¹' Set.Icc 0 1).indicator (fun g => ∫⁻ x, Ψ (g, x)) g ∂μ := by
        refine lintegral_congr fun g => ?_
        rw [lintegral_mul_const _ (show Measurable fun x => Ψ (g, L g - x) from
            hΨ.comp (measurable_const.prodMk (measurable_const.sub measurable_id))),
          lintegral_sub_left_eq_self (fun x => Ψ (g, x)) (L g)]
        by_cases hg : L g ∈ Set.Icc (0:ℝ) 1
        · rw [Set.indicator_of_mem (show g ∈ L ⁻¹' Set.Icc 0 1 from hg), hJ, Set.indicator_of_mem hg]; simp
        · rw [Set.indicator_of_notMem (show g ∉ L ⁻¹' Set.Icc 0 1 from hg), hJ, Set.indicator_of_notMem hg]; simp
    _ = _ := lintegral_indicator (hL measurableSet_Icc) _

theorem expo (tr : GeneralLinearForms.ReductionTheory.St_trans) (H : X → ℂ) (hH : Measurable H) (C : ℝ) (hC : ∀ g, ‖H g‖ ≤ C)
    (hHA : ∀ γ g, H (A γ g) = H g) (hHT : ∀ t g, H (T t g) = H g) (hfin : μ (L ⁻¹' Set.Icc 0 1) < ⊤)
    (w : ℂ) (hw : 0 < w.re) :
    IntegrableOn (fun g => H g * exp (w * L g)) {g | L g < 0} μ ∧
      ∫ g in {g | L g < 0}, H g * exp (w * L g) ∂μ = (∫ g in L ⁻¹' Set.Icc 0 1, H g ∂μ) / w := by
  have m1 : Measurable fun g => H g * exp (w * L g) :=
    hH.mul (measurable_exp.comp (measurable_const.mul (measurable_ofReal.comp hL)))
  have m2 : Measurable fun p : X × ℝ => H p.1 * exp (w * p.2) :=
    (hH.comp measurable_fst).mul (measurable_exp.comp (measurable_const.mul (measurable_ofReal.comp measurable_snd)))
  obtain ⟨hi, he⟩ := tr X (X × ℝ) (μ.restrict {g | L g < 0})
    ((μ.restrict (L ⁻¹' Set.Icc 0 1)).prod (volume.restrict (Set.Iio 0))) (fun g => H g * exp (w * L g))
    (fun p => H p.1 * exp (w * p.2)) 1 one_pos m1 m2 (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul, lintegral_prod (fun p : X × ℝ => h (H p.1 * exp (w * p.2))) (hh.comp m2).aemeasurable,
        ← lintegral_indicator (measurableSet_lt hL measurable_const)]
      have := slice μ L hL A T hLA hLT hT
        ((Prod.snd ⁻¹' Set.Iio 0).indicator fun p : X × ℝ => h (H p.1 * exp (w * p.2)))
        ((hh.comp m2).indicator (measurable_snd measurableSet_Iio))
        (fun γ g x => by simp only [Set.indicator_apply, Set.mem_preimage, hHA])
        (fun t g x => by simp only [Set.indicator_apply, Set.mem_preimage, hHT])
      refine Eq.trans (lintegral_congr fun g => ?_) (this.trans (lintegral_congr fun g => ?_))
      · simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Iio, Set.mem_setOf_eq]
      · rw [← lintegral_indicator measurableSet_Iio]
        refine lintegral_congr fun x => ?_
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Iio])
  have i1 : Integrable H (μ.restrict (L ⁻¹' Set.Icc 0 1)) :=
    Measure.integrableOn_of_bounded hfin.ne hH.aestronglyMeasurable (Eventually.of_forall hC)
  have i2 : Integrable (fun x : ℝ => exp (w * x)) (volume.restrict (Set.Iio 0)) :=
    (integrableOn_exp_mul_complex_Iic hw 0).mono_set Set.Iio_subset_Iic_self
  refine ⟨hi.2 (i1.mul_prod i2), ?_⟩
  rw [he, integral_prod_mul H (fun x : ℝ => exp (w * x)), ← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Iic hw]
  simp [div_eq_mul_inv]
end pure

end GeneralLinearForms.Proofs₂.DeterminantSlices
