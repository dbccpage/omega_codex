import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitBaseStep.PairSubstitution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepZero

section inst
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
instance sigmaFiniteAdditiveMeasure (Q : QS G) : SigmaFinite Q.D.dx := by have := Q.D.haar; infer_instance
instance auxiliary_property_holds₂ (Q : QS G) : SigmaFinite Q.splitQuotientMeasure := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have e : Q.splitQuotientMeasure = (Real.toNNReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ)))) • Q.D.dx := by
    rw [QS.splitQuotientMeasure, ENNReal.smul_def]; rfl
  rw [e]; infer_instance
instance sigmaFinite_orbitMeasure (Q : QS G) (n r j : ℕ) : SigmaFinite (Q.FactoredOrbitalMeasure n r j) := by unfold QS.FactoredOrbitalMeasure; infer_instance
end inst

theorem fubini_integral_swap_transfer {V P W : Type} [MeasurableSpace V] [MeasurableSpace P] [MeasurableSpace W]
    (μ : Measure V) (M' : Measure P) (N : Measure W) [SigmaFinite μ] [SigmaFinite M'] [SigmaFinite N]
    (T : (V × W) ≃ᵐ (V × P)) (hT1 : ∀ w, (T w).1 = w.1)
    (hTf : ∀ y, MeasurePreserving (fun w => (T (y, w)).2) N M') (hT : MeasurePreserving T (μ.prod N) (μ.prod M'))
    (Lf : V → P → ℂ) (Rf : W → ℂ) (e : V → W → ℂ) (he : ∀ y w, ‖e y w‖ = 1)
    (hem : Measurable (Function.uncurry e)) (y0 : V) (he0 : ∀ w, e y0 w = 1)
    (hid : ∀ y w, Lf y (T (y, w)).2 = e y w * Rf w) (hL0 : Integrable (Lf y0) M')
    (η : V → ℂ) (hη : Integrable η μ) :
    ∫ p, (∫ y, η y * Lf y p ∂μ) ∂M' = ∫ w, (∫ y, η y * e y w ∂μ) * Rf w ∂N := by
  have hR : Integrable Rf N := by
    have h := ((hTf y0).integrable_comp hL0.aestronglyMeasurable).2 hL0
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply, hid, he0, one_mul]
  have hH : Integrable (fun z : V × W => η z.1 * (e z.1 z.2 * Rf z.2)) (μ.prod N) := by
    have h0 : Integrable (fun z : V × W => η z.1 * Rf z.2) (μ.prod N) := hη.mul_prod hR
    refine (h0.bdd_mul (c := 1) hem.aestronglyMeasurable (Filter.Eventually.of_forall fun z => (he z.1 z.2).le)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    show e z.1 z.2 * (η z.1 * Rf z.2) = _; ring
  have eJ : (fun z : V × P => η z.1 * Lf z.1 z.2) ∘ T = fun z : V × W => η z.1 * (e z.1 z.2 * Rf z.2) := by
    funext z
    simp only [Function.comp_apply, hT1]
    rw [show (T z).2 = (T (z.1, z.2)).2 from rfl, hid]
  have hJ : Integrable (fun z : V × P => η z.1 * Lf z.1 z.2) (μ.prod M') := by
    rw [← hT.integrable_comp_emb T.measurableEmbedding, eJ]; exact hH
  rw [integral_integral_swap (f := fun p y => η y * Lf y p) hJ.swap, ← integral_prod _ hJ,
    ← hT.integral_comp T.measurableEmbedding]
  have e2 : ∀ z, η (T z).1 * Lf (T z).1 (T z).2 = η z.1 * (e z.1 z.2 * Rf z.2) := fun z => congrFun eJ z
  simp only [e2]
  rw [integral_prod_symm _ hH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only; ring

theorem fubini_integrable_integral_mul_levelRightIntegrand {V P W : Type} [MeasurableSpace V] [MeasurableSpace P] [MeasurableSpace W]
    (μ : Measure V) (M' : Measure P) (N : Measure W) [SigmaFinite μ] [SigmaFinite M'] [SigmaFinite N]
    (T : (V × W) ≃ᵐ (V × P))
    (hTf : ∀ y, MeasurePreserving (fun w => (T (y, w)).2) N M')
    (Lf : V → P → ℂ) (Rf : W → ℂ) (e : V → W → ℂ) (he : ∀ y w, ‖e y w‖ = 1)
    (hem : Measurable (Function.uncurry e)) (y0 : V) (he0 : ∀ w, e y0 w = 1)
    (hid : ∀ y w, Lf y (T (y, w)).2 = e y w * Rf w) (hL0 : Integrable (Lf y0) M')
    (η : V → ℂ) (hη : Integrable η μ) :
    Integrable (fun w => (∫ y, η y * e y w ∂μ) * Rf w) N := by
  have hR : Integrable Rf N := by
    have h := ((hTf y0).integrable_comp hL0.aestronglyMeasurable).2 hL0
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply, hid, he0, one_mul]
  have hH : Integrable (fun z : V × W => η z.1 * (e z.1 z.2 * Rf z.2)) (μ.prod N) := by
    have h0 : Integrable (fun z : V × W => η z.1 * Rf z.2) (μ.prod N) := hη.mul_prod hR
    refine (h0.bdd_mul (c := 1) hem.aestronglyMeasurable (Filter.Eventually.of_forall fun z => (he z.1 z.2).le)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    show e z.1 z.2 * (η z.1 * Rf z.2) = _; ring
  refine hH.integral_prod_right.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only; ring

end ArtinGaloisProofs.SplitOrbitStepZero
