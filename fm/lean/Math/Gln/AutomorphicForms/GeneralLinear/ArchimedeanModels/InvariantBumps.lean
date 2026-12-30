import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpOperatorLinearity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def InvariantBumpExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (U : Set (GL (Fin n) 𝕜)), IsOpen U → (1 : GL (Fin n) 𝕜) ∈ U → ∃ β : Mx n 𝕜 → ℝ, IsSymmetricBumpKernel β ∧ (∀ (o x : GL (Fin n) 𝕜), IsUnitaryGL o → β (o * x * o⁻¹).val = β x.val) ∧ ∀ x : GL (Fin n) 𝕜, β x.val ≠ 0 → x ∈ U
def BumpCommutesWithIsotypicMean : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (β : Mx n 𝕜 → ℝ) (ε φ : GL (Fin n) 𝕜 → ℂ), μ.IsAddHaarMeasure → NuK ν → IsSymmetricBumpKernel β → (∀ (o x : GL (Fin n) 𝕜), IsUnitaryGL o → β (o * x * o⁻¹).val = β x.val) → Continuous ε → Continuous φ →
  Continuous (Rb μ (MonoidHom.id _) (fun x => (β x.val : ℂ)) φ) ∧ Continuous (eK ν (MonoidHom.id _) ε φ) ∧ (∀ g, IGc μ fun x => (β x.val : ℂ) * φ (g * x)) ∧
  ∀ g, Rb μ (MonoidHom.id _) (fun x => (β x.val : ℂ)) (eK ν (MonoidHom.id _) ε φ) g = eK ν (MonoidHom.id _) ε (Rb μ (MonoidHom.id _) (fun x => (β x.val : ℂ)) φ) g
def BumpOperatorApproximatesScalar : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (β : Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → IsSymmetricBumpKernel β → ∃ c : ℝ, 0 < c ∧ ∀ (φ : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) (δ : ℝ), Continuous φ →
  (∀ x : GL (Fin n) 𝕜, β x.val ≠ 0 → ‖φ (g * x) - φ g‖ ≤ δ) → ‖Rb μ (MonoidHom.id _) (fun x => (β x.val : ℂ)) φ g - c * φ g‖ ≤ δ * c

end GeneralLinearForms.ArchimedeanModels
