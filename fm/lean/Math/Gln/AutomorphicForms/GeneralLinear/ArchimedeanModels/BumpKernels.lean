import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FiniteDimension

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def BumpIsDifferentiableKernel : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (β : Mx n 𝕜 → ℝ), IsSymmetricBumpKernel β → ∃ ρ : ℝ, ∀ ρ' : ℝ, ρ ≤ ρ' → ∀ N : ℕ, IsCompactlySupportedContDiffKernel N ρ' fun x : GL (Fin n) 𝕜 => (β x.val : ℂ)

end GeneralLinearForms.ArchimedeanModels
