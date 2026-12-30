import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs.MinkowskiIntegralInequality
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z} [SFinite μ] [SFinite ν]

theorem lintegral_meas {G : Z × X → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x, (∫⁻ z, G (z, x) ∂ν) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ∫⁻ z, (∫⁻ x, G (z, x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∂ν := by
  set N : Z → ℝ≥0∞ := fun z => (∫⁻ x, G (z, x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) with hN
  have hNm : Measurable N := ((hG.pow_const _).lintegral_prod_right').pow_const _
  have hx : ∀ x, Measurable fun z => G (z, x) := fun x => hG.comp measurable_prodMk_right
  have hz : ∀ z, Measurable fun x => G (z, x) := fun z => hG.comp measurable_prodMk_left
  have key : ∫⁻ x, (∫⁻ z, G (z, x) ∂ν) ^ (2 : ℝ) ∂μ ≤ (∫⁻ z, N z ∂ν) ^ (2 : ℝ) := by
    simp only [ENNReal.rpow_two, sq]
    rw [← lintegral_prod_mul hNm.aemeasurable hNm.aemeasurable]
    simp only [fun x => (lintegral_prod_mul (μ := ν) (ν := ν) (hx x).aemeasurable (hx x).aemeasurable).symm]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by
      exact (hG.comp ((measurable_snd.fst).prodMk measurable_fst)).mul (hG.comp ((measurable_snd.snd).prodMk measurable_fst))))]
    exact lintegral_mono fun p => ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (hz p.1).aemeasurable (hz p.2).aemeasurable
  refine (ENNReal.rpow_le_rpow key (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul]; norm_num

theorem lintegral_le {G : Z × X → ℝ≥0∞} (hG : AEMeasurable G (ν.prod μ)) :
    (∫⁻ x, (∫⁻ z, G (z, x) ∂ν) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ∫⁻ z, (∫⁻ x, G (z, x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∂ν := by
  have h1 := Measure.ae_ae_of_ae_prod hG.ae_eq_mk
  have h2 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hG.ae_eq_mk)
  refine le_of_eq_of_le ?_ ((lintegral_meas (μ := μ) (ν := ν) hG.measurable_mk).trans_eq ?_)
  · congr 1
    exact lintegral_congr_ae (h2.mono fun x hx => by beta_reduce; congr 1; exact lintegral_congr_ae hx)
  · exact lintegral_congr_ae (h1.mono fun z hz => by beta_reduce; congr 1; exact lintegral_congr_ae (hz.mono fun x hx => by beta_reduce; rw [hx]))

theorem eLpNorm_integral_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Z → X → V} (hF : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ)) :
    eLpNorm (fun x => ∫ z, F z x ∂ν) 2 μ ≤ ∫⁻ z, eLpNorm (F z) 2 μ ∂ν := by
  have h1 : AEStronglyMeasurable (fun x => ∫ z, F z x ∂ν) μ := hF.prod_swap.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top h1,
    lintegral_congr_ae (hF.prodMk_left.mono fun z hz => eLpNorm_eq_lintegral_rpow_enorm_toReal (f := F z) two_ne_zero ENNReal.ofNat_ne_top hz),
    ENNReal.toReal_ofNat]
  refine le_trans ?_ (lintegral_le hF.enorm)
  gcongr with x
  exact enorm_integral_le_lintegral_enorm _

end GeneralLinearForms.Arcs.MinkowskiIntegralInequality
