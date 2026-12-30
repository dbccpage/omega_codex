import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

def AdelicTestFunctionMeasurable : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (T : Finset (Pl k)) (N a : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ), Continuous b → Measurable fun y : G k n => ThV v T N a b (MatrixZetaIntegrals.vec y.val)

end GeneralLinearForms.LocalZetaFunction
