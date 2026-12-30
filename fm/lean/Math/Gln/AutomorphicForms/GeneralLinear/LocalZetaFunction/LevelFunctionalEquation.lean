import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.FunctionalEquationSteps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

def LocalFunctionalEquationOfLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) (c : ℤ → ℂ) (M₀ : (Ad k)ˣ), Eigen f → HasScalarZetaCoefficients v μ f c → ∃ M φ, (∀ u, ‖pv u M.val‖ ≤ ‖pv u M₀.val‖) ∧ ‖pv v M.val‖ < 1 ∧ InCuspidalClass f φ ∧ Lev Set.univ M φ ∧ IsSimpleVector v M φ ∧ ∃ C : ℂ, C ≠ 0 ∧ LocalFunctionalEquationAt v μ f c M φ C

end GeneralLinearForms.LocalZetaFunction
