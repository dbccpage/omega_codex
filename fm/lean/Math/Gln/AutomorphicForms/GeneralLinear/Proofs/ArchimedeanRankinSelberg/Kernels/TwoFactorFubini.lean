import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionMerge

variable {G : Type} [CommGroup G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G) [SFinite ν] [ν.IsMulLeftInvariant]

theorem alg (a u p q : G) : a / u * q = a * (p * q) / (u * p) := by
  rw [eq_div_iff_mul_eq']
  rw [show a / u * q * (u * p) = (a / u * u) * (p * q) by ac_rfl, div_mul_cancel]

theorem two {X : Type} [MeasurableSpace X] (α : Measure X) [SFinite α] (P : X → ℂ) (m0 m1 : X → G) (hm0 : Measurable m0) (hm1 : Measurable m1)
    (k0 k1 : G → ℂ) (hk0 : Measurable k0) (hk1 : Measurable k1) (a : G) (hP : AEStronglyMeasurable P α)
    (hI : ∀ t, Integrable (fun u => k0 u * k1 (t / u)) ν) (N : G → ℝ) (hN : ∀ t, ∫ u, ‖k0 u * k1 (t / u)‖ ∂ν ≤ N t)
    (hPN : Integrable (fun x => ‖P x‖ * N (a * (m0 x * m1 x))) α) :
    ∫ x, P x * (∫ u, k0 u * k1 (a * (m0 x * m1 x) / u) ∂ν) ∂α = ∫ u, ∫ x, P x * (k0 (u * m0 x) * k1 (a / u * m1 x)) ∂α ∂ν := by
  have e : ∀ x u, k0 (u * m0 x) * k1 (a / u * m1 x) = (fun u => k0 u * k1 (a * (m0 x * m1 x) / u)) (u * m0 x) := fun x u => by
    simp only; rw [alg a u (m0 x) (m1 x)]
  have h1f : AEStronglyMeasurable (fun z : X × G => P z.1 * (k0 (z.2 * m0 z.1) * k1 (a / z.2 * m1 z.1))) (α.prod ν) := by
    refine hP.comp_fst.mul (Measurable.aestronglyMeasurable ?_)
    exact (hk0.comp (measurable_snd.mul (hm0.comp measurable_fst))).mul (hk1.comp ((measurable_const.div measurable_snd).mul (hm1.comp measurable_fst)))
  have hint : Integrable (fun z : X × G => P z.1 * (k0 (z.2 * m0 z.1) * k1 (a / z.2 * m1 z.1))) (α.prod ν) := by
    rw [integrable_prod_iff h1f]
    constructor
    · refine Eventually.of_forall fun x => ?_
      simp only [e]
      exact ((hI (a * (m0 x * m1 x))).comp_mul_right (m0 x)).const_mul (P x)
    · refine Integrable.mono' hPN h1f.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [norm_mul (P x), e]
      rw [integral_const_mul, integral_mul_right_eq_self (fun u => ‖k0 u * k1 (a * (m0 x * m1 x) / u)‖) (m0 x)]
      exact mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _)
  rw [← integral_integral_swap (f := fun x u => P x * (k0 (u * m0 x) * k1 (a / u * m1 x))) hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [e]
  rw [integral_const_mul, integral_mul_right_eq_self (fun u => k0 u * k1 (a * (m0 x * m1 x) / u)) (m0 x)]

end GeneralLinearForms.Proofs₂.KernelConvolutionMerge
