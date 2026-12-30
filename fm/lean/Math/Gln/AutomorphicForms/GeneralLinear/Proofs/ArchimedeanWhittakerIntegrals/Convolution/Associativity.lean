import Mathlib

open MeasureTheory Measure Set Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitsConvolutionProperties

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (ν : Measure G) [SFinite ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

def cv (a b : G → ℂ) (t : G) : ℂ := ∫ u, a u * b (t / u) ∂ν

theorem groupConvolution_comm (a b : G → ℂ) : cv ν a b = cv ν b a := by
  funext t
  unfold cv
  rw [← integral_div_left_eq_self (fun u => b u * a (t / u)) ν t]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [mul_comm]

theorem int_prod {a b : G → ℂ} (ha : Integrable a ν) (hb : Integrable b ν) :
    Integrable (fun z : G × G => a z.1 * b (z.2 / z.1)) (ν.prod ν) := by
  have h := ha.mul_prod hb
  have h2 := ((measurePreserving_prod_inv_mul ν ν).integrable_comp h.aestronglyMeasurable).2 h
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp [div_eq_inv_mul]

theorem integral_groupConvolution {a b : G → ℂ} (ha : Integrable a ν) (hb : Integrable b ν) :
    ∫ t, cv ν a b t ∂ν = (∫ t, a t ∂ν) * ∫ t, b t ∂ν := by
  unfold cv
  rw [← integral_integral_swap (f := fun u t => a u * b (t / u)) (int_prod ν ha hb)]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [integral_const_mul, integral_div_right_eq_self (fun t => b t) u]

theorem groupConvolution_assoc {a b c : G → ℂ} (ha : Integrable a ν) (hb : Integrable b ν) (hc : Continuous c) {C : ℝ}
    (hC : ∀ t, ‖c t‖ ≤ C) : cv ν (cv ν a b) c = cv ν a (cv ν b c) := by
  funext t
  have hi : Integrable (Function.uncurry fun v u => a v * b (u / v) * c (t / u)) (ν.prod ν) := by
    refine (int_prod ν ha hb).mul_bdd (c := C) ?_ (Eventually.of_forall fun z => hC _)
    exact (hc.comp (continuous_const.div' continuous_snd)).aestronglyMeasurable
  calc cv ν (cv ν a b) c t = ∫ u, ∫ v, a v * b (u / v) * c (t / u) ∂ν ∂ν := by
        unfold cv
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        rw [integral_mul_const]
    _ = ∫ v, ∫ u, a v * b (u / v) * c (t / u) ∂ν ∂ν := (integral_integral_swap hi).symm
    _ = cv ν a (cv ν b c) t := by
        unfold cv
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only
        rw [← integral_const_mul, ← integral_mul_right_eq_self _ v]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only
        rw [mul_div_cancel_right, mul_assoc, div_div, mul_comm w v]

end GeneralLinearForms.Proofs₂.UnitsConvolutionProperties
