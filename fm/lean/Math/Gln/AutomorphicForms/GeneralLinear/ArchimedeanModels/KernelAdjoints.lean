import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ApproximateUnits

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def AdjointOfDifferentiableKernel : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n N : ℕ) (ρ : ℝ) (F : GL (Fin n) 𝕜 → ℂ), μ.IsAddHaarMeasure → IsCompactlySupportedContDiffKernel N ρ F → IsCompactlySupportedContDiffKernel N ρ (fun x => conj (F x⁻¹)) ∧ IsRapidlyIntegrableKernel μ F
def KernelProductAdjointPair : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)), μ.IsAddHaarMeasure → IsClosedInvariantFormSpace f M 𝒰 → (∀ v, v ∈ 𝒱 ↔ v ∈ 𝒰 ∧ IsSmoothVector₃ v) → ∀ F : ι → GL (Fin f.n) 𝕜 → ℂ, (∀ i, IsRapidlyIntegrableKernel μ (F i)) → ∃ T T' : 𝒱 →ₗ[ℂ] 𝒱, (∀ b : 𝒱, ((T b).1 : G k f.n → ℂ) = complexKernelOperatorProd μ A F b.1) ∧
  (∀ b : 𝒱, ((T' b).1 : G k f.n → ℂ) = complexKernelOperatorProd μ A (fun i x => conj (F i x⁻¹)) b.1) ∧ ∀ a b : 𝒱, ip ((T a).1 : G k f.n → ℂ) b.1 = ip (a.1 : G k f.n → ℂ) (T' b).1

end GeneralLinearForms.ArchimedeanModels
