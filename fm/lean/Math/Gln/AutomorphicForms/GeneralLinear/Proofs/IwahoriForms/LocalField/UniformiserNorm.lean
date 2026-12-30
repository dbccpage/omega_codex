import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformiserNorm₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem nrm_unif (hq1 : NumberFieldPlaces.St_q1) (B : AdeleComponentProperties k) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    ‖ϖ.val‖ = (q v)⁻¹ ∧ ‖ϖ.val‖ < 1 := by
  have e : ‖ϖ.val‖ = (q v)⁻¹ := by rw [((B.nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
  refine ⟨e, ?_⟩
  rw [e]; exact inv_lt_one_of_one_lt₀ (by have := (hq1 k).1 v; linarith)

end GeneralLinearForms.Proofs₂.UniformiserNorm₂
