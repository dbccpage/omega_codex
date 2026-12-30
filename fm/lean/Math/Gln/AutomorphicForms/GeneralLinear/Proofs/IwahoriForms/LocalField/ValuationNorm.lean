import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.IwahoriSubgroup.BlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriBlockMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem vlt (Bs : AdeleComponentProperties k) (x : v.adicCompletion k) : Valued.v x < 1 ↔ ‖x‖ < 1 := by
  rw [← not_le, ← not_le, ← map_one (Valued.v : Valuation (v.adicCompletion k) _), ← norm_one (α := v.adicCompletion k)]
  exact not_congr ((Bs.nrm v 1).2.2 x).1.symm

end GeneralLinearForms.Proofs₂.IwahoriBlockMatrices
