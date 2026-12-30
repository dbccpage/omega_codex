import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.ProductIntegrability
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.SmoothingKernels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelStrongApproximation
open GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : St_base → SliceMeasureIntegration → ReductionTheory.St_sl → KernelsHeckeCharacters.St_sa2 := by
  intro hb hs hsl k _ _ _ m F φ hm hF hqF hzF hFi hqφ hzφ
  have : IsFiniteMeasure (mu0 k m) := (hs k m hm).1
  have : (Measure.haar : Measure (G k m)).IsMulRightInvariant := (hb.unimodular₂ k m).1
  have : (Measure.haar : Measure (G k m)).IsInvInvariant := inv_of_right _
  refine ⟨fun y => ?_, eq_zero_of_integral_norm_sq_eq_zero hsl hm φ hqφ hzφ, fun M α hK => ?_⟩
  · exact (tr hb hs hm (fun g => F g * φ g) (hF.mul φ.continuous).measurable
      (fun γ g hγ => by simp only [hqF γ g hγ, hqφ γ g hγ])
      (fun x g => by simp only [hzF x g, hzφ x g]) y).2
  have hαi : Integrable (fun y => (α y : ℂ)) (Measure.haar : Measure (G k m)) :=
    (continuous_ofReal.comp hK.cont).integrable_of_hasCompactSupport (hK.cpt.comp_left Complex.ofReal_zero)
  have h1 := int1 hs hm F φ α hF hFi hqF hzF hK.cont hαi
  have h2 := int2 F φ α hF hFi hK.cont hαi
  have hstep : ∀ y, ∫ g, (α y : ℂ) * F (g * y) * φ g ∂mu0 k m =
      ∫ g, F g * ((α y : ℂ) * φ (g * y⁻¹)) ∂mu0 k m := by
    intro y
    have hq' : ∀ γ, IsUnipotentFromRow m γ → ∀ g, F (rat γ * g) = F g ∧ φ (rat γ * g) = φ g :=
      fun γ hγ g => ⟨hqF γ g hγ, hqφ γ g hγ⟩
    have e := (tr hb hs hm (fun g => F g * ((α y : ℂ) * φ (g * y⁻¹)))
      (hF.mul (continuous_const.mul (φ.continuous.comp (continuous_id.mul continuous_const)))).measurable
      (fun γ g hγ => by simp only [mul_assoc, (hq' γ hγ _).1, (hq' γ hγ _).2])
      (fun x g => by simp only [mul_assoc, hzF x g, hzφ x (g * y⁻¹)]) y).2
    rw [← e]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [mul_inv_cancel_right]
    ring
  have hinv : ∀ g, ∫ y, F g * ((α y : ℂ) * φ (g * y⁻¹)) ∂Measure.haar = F g * cv α φ g := by
    intro g
    rw [integral_const_mul]
    congr 1
    have e := integral_inv_eq_self (fun y => (α y⁻¹ : ℂ) * φ (g * y)) (Measure.haar : Measure (G k m))
    simp only [inv_inv, hK.inv] at e
    exact e
  calc ∫ g, cv α F g * φ g ∂mu0 k m
      = ∫ g, ∫ y, (α y : ℂ) * F (g * y) * φ g ∂Measure.haar ∂mu0 k m :=
        integral_congr_ae (Eventually.of_forall fun g => (integral_mul_const (φ g) _).symm)
    _ = ∫ y, ∫ g, (α y : ℂ) * F (g * y) * φ g ∂mu0 k m ∂Measure.haar := integral_integral_swap h1
    _ = ∫ y, ∫ g, F g * ((α y : ℂ) * φ (g * y⁻¹)) ∂mu0 k m ∂Measure.haar :=
        integral_congr_ae (Eventually.of_forall hstep)
    _ = ∫ g, ∫ y, F g * ((α y : ℂ) * φ (g * y⁻¹)) ∂Measure.haar ∂mu0 k m := (integral_integral_swap h2).symm
    _ = ∫ g, F g * cv α φ g ∂mu0 k m := integral_congr_ae (Eventually.of_forall hinv)

end GeneralLinearForms.Proofs₂.KernelStrongApproximation
