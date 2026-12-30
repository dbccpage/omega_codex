import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.Measurability
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetEquation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity

def ZetaFactorEntireNonzero : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M (g : Sys k) (φ : G k n → ℂ), 0 < n → Vec S M g φ → ∃ ε b, Bump (k := k) (n := n) ε b ∧ Differentiable ℂ (fun w => A0 M (fun x => (b x : ℂ)) φ w) ∧ ∃ w : ℂ, A0 M (fun x => (b x : ℂ)) φ w ≠ 0
def SchwartzBruhatProductContinuous : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ), (∀ u ∈ P, IsLocallyConstant (Ψ u)) → Continuous b → Continuous (AdelicProductTestFunction P Ψ b)
def TransformOfTestFunctionIsTest : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], ∀ Ψ ∈ TsF (v.adicCompletion k) n, LocalMatrixFourierTransform₂ v μ Ψ ∈ TsF (v.adicCompletion k) n
def SatakeParametersUnique : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (φ : G k n → ℂ) a a', φ ≠ 0 → Sat u φ a → Sat u φ a' → a = a'

end GeneralLinearForms.LocalZetaFunction
