import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.IwahoriHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k)
def RightTranslationAt {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (F : G k n → ℂ) : G k n → ℂ := fun g => F (g * finitePlaceEmbedding v x)
end

def SymmetricEigenvectorParseval : Prop := ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (V : Submodule ℂ (BoundedContinuousFunction X ℂ)) (A : V →ₗ[ℂ] V) (C : ℝ),
  IsClosed (V : Set (BoundedContinuousFunction X ℂ)) → (∀ φ : V, ‖(A φ).1‖ ≤ C * ∫ x, ‖φ.1 x‖ ∂μ) → (∀ φ ψ : V, ∫ x, (A φ).1 x * conj (ψ.1 x) ∂μ = ∫ x, φ.1 x * conj ((A ψ).1 x) ∂μ) →
  ∀ (φ : V) (ε : ℝ), 0 < ε → ∃ (F : Finset ℂ) (x : ℂ → V), (∀ c ∈ F, c ≠ 0 ∧ x c ∈ Module.End.eigenspace A c) ∧ ‖(A (A (A φ))).1 - ∑ c ∈ F, (x c).1‖ < ε

end GeneralLinearForms.IwahoriForms
