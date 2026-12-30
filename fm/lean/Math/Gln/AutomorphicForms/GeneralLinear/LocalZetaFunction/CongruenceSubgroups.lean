import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

def CongruenceSubgroupConjugate : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (y : GL (Fin n) (v.adicCompletion k)), t ≠ 0 → ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t', y * κ * y⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t
def LocallyConstantOfHasLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ), t ≠ 0 → HasLevelAlong v (MonoidHom.id _) t F → IsLocallyConstant F

end GeneralLinearForms.LocalZetaFunction
