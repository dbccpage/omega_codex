import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpOperators

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def BumpOperatorLinear : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i : ι) (β : Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → IsSymmetricBumpKernel β →
  ∀ (c : ℂ) (φ ψ : AdelicBoundedContinuous k n), cJ μ A i (fun x => (β x.val : ℂ)) ((c • φ + ψ : AdelicBoundedContinuous k n) : G k n → ℂ) = c • cJ μ A i (fun x => (β x.val : ℂ)) φ + cJ μ A i (fun x => (β x.val : ℂ)) ψ

end GeneralLinearForms.ArchimedeanModels
