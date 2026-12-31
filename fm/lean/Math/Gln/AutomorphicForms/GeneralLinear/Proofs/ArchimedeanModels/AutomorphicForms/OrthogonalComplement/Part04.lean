import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.ProductIntegrability

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrthogonalComplementPartFour
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → InvariantSpaceCommonCharacter → LevelConvolutionSymmetric := by
  intro hb hs hW k _ _ _ f M 𝒰 α hCS hK v hv w hw
  obtain ⟨u, hu⟩ := hW k f M 𝒰 hCS
  have hm := f.pos
  have : IsFiniteMeasure (mu0 k f.n) := (hs k f.n hm).1
  have : (Measure.haar : Measure (G k f.n)).IsMulRightInvariant := (hb.unimodular₂ k f.n).1
  have : (Measure.haar : Measure (G k f.n)).IsInvInvariant := inv_of_right _
  obtain ⟨⟨hqv, -⟩, -, hzv⟩ := hu v hv
  obtain ⟨⟨hqw, -⟩, -, hzw⟩ := hu w hw
  set ψ : AdelicBoundedContinuous k f.n := star w with hψ
  have hψa : ∀ g, ψ g = conj (w g) := fun g => rfl
  have hαi : Integrable (fun y => (α y : ℂ)) (Measure.haar : Measure (G k f.n)) :=
    (continuous_ofReal.comp hK.cont).integrable_of_hasCompactSupport (hK.cpt.comp_left Complex.ofReal_zero)
  have h2 := int2 (v : G k f.n → ℂ) ψ α v.continuous (v.integrable _) hK.cont hαi
  have h1 : Integrable (Function.uncurry fun g y => (α y : ℂ) * v (g * y) * ψ g) ((mu0 k f.n).prod (Measure.haar : Measure (G k f.n))) := by
    have hc : Continuous fun z : G k f.n × G k f.n => (α z.2 : ℂ) * v (z.1 * z.2) * ψ z.1 :=
      ((continuous_ofReal.comp (hK.cont.comp continuous_snd)).mul (v.continuous.comp (continuous_fst.mul continuous_snd))).mul
        (ψ.continuous.comp continuous_fst)
    refine Integrable.mono' ((integrable_const ‖v‖).mul_prod (hαi.norm.mul_const ‖ψ‖)) hc.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    show ‖(α z.2 : ℂ) * v (z.1 * z.2) * ψ z.1‖ ≤ ‖v‖ * (‖(α z.2 : ℂ)‖ * ‖ψ‖)
    rw [norm_mul, norm_mul]
    calc ‖(α z.2 : ℂ)‖ * ‖v (z.1 * z.2)‖ * ‖ψ z.1‖ ≤ ‖(α z.2 : ℂ)‖ * ‖v‖ * ‖ψ‖ := by
          gcongr
          · exact v.norm_coe_le_norm _
          · exact ψ.norm_coe_le_norm _
      _ = _ := by ring
  have hstep : ∀ y, ∫ g, (α y : ℂ) * v (g * y) * ψ g ∂mu0 k f.n = ∫ g, v g * ((α y : ℂ) * ψ (g * y⁻¹)) ∂mu0 k f.n := by
    intro y
    have e := (tr hb hs hm (fun g => v g * ((α y : ℂ) * ψ (g * y⁻¹)))
      (v.continuous.mul (continuous_const.mul (ψ.continuous.comp (continuous_id.mul continuous_const)))).measurable
      (fun γ g hγ => by simp only [mul_assoc, hψa, hqv γ g hγ, hqw γ (g * y⁻¹) hγ])
      (fun x g => by
        simp only [mul_assoc, hψa, hzv x g, hzw x (g * y⁻¹), map_mul, ← exp_conj]
        have : exp (-(↑u * ↑x) * I) * exp (conj (-((u : ℂ) * (x : ℂ))) * conj I) = 1 := by
          rw [← exp_add]; simp
        linear_combination (v g * ((α y : ℂ) * conj (w (g * y⁻¹)))) * this) y).2
    rw [← e]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [mul_inv_cancel_right]
    ring
  have hinv : ∀ g, ∫ y, v g * ((α y : ℂ) * ψ (g * y⁻¹)) ∂Measure.haar = v g * conj (cv α w g) := by
    intro g
    rw [integral_const_mul]
    congr 1
    have e := integral_inv_eq_self (fun y => (α y⁻¹ : ℂ) * ψ (g * y)) (Measure.haar : Measure (G k f.n))
    simp only [inv_inv, hK.inv] at e
    rw [e, cv, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [hψa]
  show ∫ g, cv α v g * conj (w g) ∂mu0 k f.n = ∫ g, v g * conj (cv α w g) ∂mu0 k f.n
  calc ∫ g, cv α v g * conj (w g) ∂mu0 k f.n
      = ∫ g, ∫ y, (α y : ℂ) * v (g * y) * ψ g ∂Measure.haar ∂mu0 k f.n :=
        integral_congr_ae (Eventually.of_forall fun g => (integral_mul_const (ψ g) _).symm)
    _ = ∫ y, ∫ g, (α y : ℂ) * v (g * y) * ψ g ∂mu0 k f.n ∂Measure.haar := integral_integral_swap h1
    _ = ∫ y, ∫ g, v g * ((α y : ℂ) * ψ (g * y⁻¹)) ∂mu0 k f.n ∂Measure.haar :=
        integral_congr_ae (Eventually.of_forall hstep)
    _ = ∫ g, ∫ y, v g * ((α y : ℂ) * ψ (g * y⁻¹)) ∂Measure.haar ∂mu0 k f.n := (integral_integral_swap h2).symm
    _ = ∫ g, v g * conj (cv α w g) ∂mu0 k f.n := integral_congr_ae (Eventually.of_forall hinv)

end GeneralLinearForms.Proofs₂.OrthogonalComplementPartFour
