import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def FunctionalInTranslateSpan : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (α : List ℂ) ψ₀, InCuspidalClass f ψ₀ → IsIwahoriFixed v ψ₀ →
  (∀ i, 0 < i → i ≤ f.n → IsUOperatorEigenfunction v i ψ₀ ((√(q v) ^ (i * (f.n - i)) : ℝ) * (α.take i).prod)) → α.length = f.n → (0 : ℂ) ∉ α → ∃ ξ ∈ spn {v} ψ₀, ∃ F, Ell v f α ξ F

end GeneralLinearForms.IwahoriForms
