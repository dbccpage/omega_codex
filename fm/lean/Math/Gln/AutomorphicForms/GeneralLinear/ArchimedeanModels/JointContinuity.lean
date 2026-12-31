import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinTransforms

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def CoefficientJointContinuity : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (τ : AdelicBoundedContinuous k f.n →ₗ[ℂ] ℂ), IsClosedInvariantFormSpace f M 𝒰 → (∀ v, v ∈ 𝒱 ↔ v ∈ 𝒰 ∧ IsSmoothVector₃ v) → Ctv (DerivativeWordsBound A) 𝒱 τ → ∀ v ∈ 𝒱, Continuous fun o : ι → GL (Fin f.n) 𝕜 => τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v)

end GeneralLinearForms.ArchimedeanModels
