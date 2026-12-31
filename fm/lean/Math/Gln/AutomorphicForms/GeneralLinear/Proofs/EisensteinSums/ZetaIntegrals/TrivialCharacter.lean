import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.FunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.GodementJacquetLevelOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaTrivialCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions (vec_apply_pair)
open GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation (mem_congruenceSubgroup_of_norm_eq_one)
open GeneralLinearForms GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem isChar_one : IsChar (1 : (Ad k)ˣ →* ℂ) := ⟨continuous_const, fun z => by simp, fun x => rfl⟩

end GeneralLinearForms.Proofs₂.ZetaTrivialCharacter
