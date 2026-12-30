import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FundamentalSolution

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def BumpProductSymmetricOperator : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), μ.IsAddHaarMeasure → IsClosedInvariantFormSpace f M 𝒰 → ∀ β : ι → Mx f.n 𝕜 → ℝ, (∀ i, IsSymmetricBumpKernel (β i)) → ∃ T : 𝒰 →ₗ[ℂ] 𝒰, (∀ b : 𝒰, ((T b).1 : G k f.n → ℂ) = archKernelOperatorProd μ A β b.1) ∧
  ∀ a b : 𝒰, ip ((T a).1 : G k f.n → ℂ) b.1 = ip (a.1 : G k f.n → ℂ) (T b).1

end GeneralLinearForms.ArchimedeanModels
