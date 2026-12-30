import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HolomorphyHalfPlanes

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def NormalisedApproximateUnits : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), μ.IsAddHaarMeasure → IsClosedInvariantFormSpace f M 𝒰 → ∀ v ∈ 𝒰, ∀ ε : ℝ, 0 < ε → ∃ β : ι → Mx f.n 𝕜 → ℝ, (∀ i, IsSymmetricBumpKernel (β i)) ∧ (∀ (w : AdelicBoundedContinuous k f.n) g, ‖archKernelOperatorProd μ A β w g‖ ≤ ‖w‖) ∧ ∀ g, ‖archKernelOperatorProd μ A β v g - v g‖ ≤ ε

end GeneralLinearForms.ArchimedeanModels
