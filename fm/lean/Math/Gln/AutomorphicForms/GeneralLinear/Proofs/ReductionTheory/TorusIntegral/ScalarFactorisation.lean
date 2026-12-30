import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.CoordinateEquivalence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

def ind (z : ℝ) : ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator 1 z

theorem ind_meas : Measurable ind := measurable_const.indicator measurableSet_Icc

theorem ind_int (z : ℝ) : ∫⁻ y, ind (y + z) = 1 := by
  rw [lintegral_add_right_eq_self (fun y => ind y) z]
  simp [ind, lintegral_indicator_one measurableSet_Icc]

theorem L1 (hl : IdeleLogNormProperties k) [AdeleTopologyProperties k] (f : (Ad k)ˣ → ℝ≥0∞) (hf : Measurable f) (hinv : ∀ s a, f (zr k s * a) = f a)
    (c : ℝ) (hc : 0 < c) (Hf : ℝ → ℝ≥0∞) (hH : Measurable Hf) (r : ℝ) :
    ∫⁻ a, f a * Hf (c * ln a + r) ∂Measure.haar = (∫⁻ a, f a * ind (c * ln a) ∂Measure.haar) * ∫⁻ y, Hf y := by
  have hln : Measurable (ln (k := k)) := hl.cont.measurable
  have s1 : ∫⁻ a, f a * Hf (c * ln a + r) ∂Measure.haar =
      ∫⁻ a, (∫⁻ y, f a * Hf (c * ln a + r) * ind (y + c * ln a)) ∂Measure.haar := by
    refine lintegral_congr fun a => ?_
    rw [lintegral_const_mul (μ := volume) (f a * Hf (c * ln a + r)) (f := fun y : ℝ => ind (y + c * ln a))
      (ind_meas.comp (measurable_id.add_const _)), ind_int, mul_one]
  have hm : Measurable (Function.uncurry fun (a : (Ad k)ˣ) (y : ℝ) => f a * Hf (c * ln a + r) * ind (y + c * ln a)) :=
    ((hf.comp measurable_fst).mul (hH.comp ((measurable_const.mul (hln.comp measurable_fst)).add_const r))).mul
      (ind_meas.comp (measurable_snd.add (measurable_const.mul (hln.comp measurable_fst))))
  rw [s1, lintegral_lintegral_swap hm.aemeasurable]
  have s2 : ∀ y : ℝ, ∫⁻ a, f a * Hf (c * ln a + r) * ind (y + c * ln a) ∂Measure.haar =
      ∫⁻ b, f b * ind (c * ln b) * Hf (c * ln b + r - y) ∂Measure.haar := by
    intro y
    rw [← lintegral_mul_left_eq_self _ (zr k (-y / c))]
    refine lintegral_congr fun b => ?_
    simp only [hinv, hl.mul, logNorm_logNormSection hl]
    have e1 : c * (-y / c + ln b) + r = c * ln b + r - y := by field_simp; ring
    have e2 : y + c * (-y / c + ln b) = c * ln b := by field_simp; ring
    rw [e1, e2]; ring
  simp_rw [s2]
  have hm2 : Measurable (Function.uncurry fun (y : ℝ) (b : (Ad k)ˣ) => f b * ind (c * ln b) * Hf (c * ln b + r - y)) :=
    ((hf.comp measurable_snd).mul (ind_meas.comp (measurable_const.mul (hln.comp measurable_snd)))).mul
      (hH.comp (((measurable_const.mul (hln.comp measurable_snd)).add_const r).sub measurable_fst))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  have h3 : ∀ b : (Ad k)ˣ, ∫⁻ x, f b * ind (c * ln b) * Hf (c * ln b + r - x) = f b * ind (c * ln b) * ∫⁻ y, Hf y := by
    intro b
    rw [lintegral_const_mul (μ := volume) (f b * ind (c * ln b)) (f := fun x => Hf (c * ln b + r - x))
      (hH.comp (measurable_const.sub measurable_id)), lintegral_sub_left_eq_self Hf (c * ln b + r)]
  simp_rw [h3]
  exact lintegral_mul_const (∫⁻ y, Hf y) (f := fun b => f b * ind (c * ln b)) (hf.mul (ind_meas.comp (measurable_const.mul hln)))

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
