import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def DoubleCosetFiniteUnion : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : GL (Fin n) (v.adicCompletion k)), (MulAction.orbit (KO v n) (t : _ ⧸ KO v n)).Finite
def HeckeGeneratorCommutesWithAll : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (v : Pl k) ϖ (i : ℕ) (t : GL (Fin n) (v.adicCompletion k)) (φ : G k n → ℂ), Unif v ϖ → i ≤ n → (∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) →
  (∀ x ∈ KO v n, ∀ g, hecke v t φ (g * finitePlaceEmbedding v x) = hecke v t φ g) ∧ hecke v (blockScalarDiagonal i ϖ) (hecke v t φ) = hecke v t (hecke v (blockScalarDiagonal i ϖ) φ)
def FixedVectorInSphericalHeckeSpan : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (v : Pl k) (ψ ψ' : G k n → ℂ), (∀ x ∈ KO v n, ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g) → ψ' ∈ spn {v} ψ → (∀ x ∈ KO v n, ∀ g, ψ' (g * finitePlaceEmbedding v x) = ψ' g) →
  ψ' ∈ Submodule.span ℂ {θ | ∃ t, θ = hecke v t ψ}

end GeneralLinearForms.EigenvectorFromZeros
