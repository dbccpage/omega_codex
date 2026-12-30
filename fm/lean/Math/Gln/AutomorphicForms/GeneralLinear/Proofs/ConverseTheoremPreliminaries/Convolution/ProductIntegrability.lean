import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.HaarInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem int2 [IsFiniteMeasure (mu0 k m)] (F : G k m → ℂ) (φ : AdelicBoundedContinuous k m) (α : G k m → ℝ)
    (hF : Continuous F) (hFi : Integrable F (mu0 k m)) (hα : Continuous α)
    (hαi : Integrable (fun y => (α y : ℂ)) (Measure.haar : Measure (G k m))) :
    Integrable (Function.uncurry fun g y => F g * ((α y : ℂ) * φ (g * y⁻¹)))
      ((mu0 k m).prod (Measure.haar : Measure (G k m))) := by
  have hc : Continuous fun z : G k m × G k m => F z.1 * ((α z.2 : ℂ) * φ (z.1 * z.2⁻¹)) :=
    (hF.comp continuous_fst).mul ((continuous_ofReal.comp (hα.comp continuous_snd)).mul
      (φ.continuous.comp (continuous_fst.mul continuous_snd.inv)))
  refine Integrable.mono' (hFi.norm.mul_prod (hαi.norm.mul_const ‖φ‖)) hc.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  show ‖F z.1 * ((α z.2 : ℂ) * φ (z.1 * z.2⁻¹))‖ ≤ ‖F z.1‖ * (‖(α z.2 : ℂ)‖ * ‖φ‖)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _))
    (norm_nonneg _)

theorem int1 [IsFiniteMeasure (mu0 k m)] (hs : SliceMeasureIntegration) (hm : 0 < m) (F : G k m → ℂ) (φ : AdelicBoundedContinuous k m)
    (α : G k m → ℝ) (hF : Continuous F) (hFi : Integrable F (mu0 k m)) (hqF : IsInvariantRationalUnipotentFromRow m F) (hzF : IsPositiveScalarInvariant F)
    (hα : Continuous α) (hαi : Integrable (fun y => (α y : ℂ)) (Measure.haar : Measure (G k m))) :
    Integrable (Function.uncurry fun g y => (α y : ℂ) * F (g * y) * φ g)
      ((mu0 k m).prod (Measure.haar : Measure (G k m))) := by
  have hc : Continuous fun z : G k m × G k m => (α z.2 : ℂ) * F (z.1 * z.2) * φ z.1 :=
    ((continuous_ofReal.comp (hα.comp continuous_snd)).mul (hF.comp (continuous_fst.mul continuous_snd))).mul
      (φ.continuous.comp continuous_fst)
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖(α z.2 : ℂ) * F (z.1 * z.2) * φ z.1‖ₑ ∂((mu0 k m).prod Measure.haar) < ∞
  rw [lintegral_prod_symm _ hc.enorm.measurable.aemeasurable]
  have hK : (∫⁻ g, ‖F g‖ₑ ∂mu0 k m) * ‖φ‖ₑ < ∞ := ENNReal.mul_lt_top hFi.2 enorm_lt_top
  have htr : ∀ y, ∫⁻ g, ‖F (g * y)‖ₑ ∂mu0 k m = ∫⁻ g, ‖F g‖ₑ ∂mu0 k m := fun y =>
    trL hs hm (fun g => ‖F g‖ₑ) hF.enorm.measurable (fun γ g hγ => by simp only [hqF γ g hγ])
      (fun x g => by simp only [hzF x g]) y
  calc ∫⁻ y, ∫⁻ g, ‖(α y : ℂ) * F (g * y) * φ g‖ₑ ∂mu0 k m ∂Measure.haar
      ≤ ∫⁻ y, ‖(α y : ℂ)‖ₑ * ((∫⁻ g, ‖F g‖ₑ ∂mu0 k m) * ‖φ‖ₑ) ∂Measure.haar := by
        refine lintegral_mono fun y => ?_
        calc ∫⁻ g, ‖(α y : ℂ) * F (g * y) * φ g‖ₑ ∂mu0 k m
            ≤ ∫⁻ g, ‖(α y : ℂ)‖ₑ * ‖F (g * y)‖ₑ * ‖φ‖ₑ ∂mu0 k m := by
              refine lintegral_mono fun g => ?_
              rw [enorm_mul, enorm_mul]
              gcongr
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (φ.norm_coe_le_norm g)
          _ = ‖(α y : ℂ)‖ₑ * (∫⁻ g, ‖F (g * y)‖ₑ ∂mu0 k m) * ‖φ‖ₑ := by
              rw [lintegral_mul_const' _ _ enorm_ne_top, lintegral_const_mul' _ _ enorm_ne_top]
          _ = ‖(α y : ℂ)‖ₑ * ((∫⁻ g, ‖F g‖ₑ ∂mu0 k m) * ‖φ‖ₑ) := by rw [htr y, mul_assoc]
    _ = (∫⁻ y, ‖(α y : ℂ)‖ₑ ∂Measure.haar) * ((∫⁻ g, ‖F g‖ₑ ∂mu0 k m) * ‖φ‖ₑ) :=
        lintegral_mul_const' _ _ hK.ne
    _ < ∞ := ENNReal.mul_lt_top hαi.2 hK

end GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint
