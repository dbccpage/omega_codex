import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def BoundedContinuousModerateGrowth : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i : ι) (v : G k n → ℂ),
  Continuous v → (∃ C, ∀ g, ‖v g‖ ≤ C) → LG (jA A i) v

end GeneralLinearForms.ArchimedeanParameters
