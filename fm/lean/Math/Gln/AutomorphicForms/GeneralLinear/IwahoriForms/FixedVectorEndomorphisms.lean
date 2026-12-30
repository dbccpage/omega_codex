import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def FixedVectorsFiniteDimensional : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ ϖ (P : Set (GL (Fin f.n) (v.adicCompletion k))), Unif v ϖ → InCuspidalClass f φ → PrincipalCongruenceSubgroup₉ v f.n (ϖ : v.adicCompletion k) ⊆ P →
  ∃ V : Submodule ℂ (G k f.n → ℂ), FiniteDimensional ℂ V ∧ ∀ ψ, ψ ∈ V ↔ ψ ∈ spn {v} φ ∧ ∀ x ∈ P, ∀ y, ψ (y * finitePlaceEmbedding v x) = ψ y
def IwahoriEndomorphismsCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ (φ : G k n → ℂ) (V : Submodule ℂ (G k n → ℂ)), Unif v ϖ → (∀ ψ, ψ ∈ V ↔ ψ ∈ spn {v} φ ∧ IsIwahoriFixed v ψ) →
  ∃ T : Fin n → Module.End ℂ V, (∀ a b, Commute (T a) (T b)) ∧ ∀ a (ψ : V), ((T a ψ : V) : G k n → ℂ) = IwahoriHeckeOperator₆ v ϖ (a.val + 1) ψ

end GeneralLinearForms.IwahoriForms
