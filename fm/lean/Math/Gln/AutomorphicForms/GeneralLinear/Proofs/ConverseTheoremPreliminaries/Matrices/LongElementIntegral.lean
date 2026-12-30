import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongElementConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}

theorem wl_mem_KO : (wl n : GL (Fin n) (v.adicCompletion k)) ∈ KO v n :=
  IntegralGroupCriterion.mem_maximalCompact_iff_valued_le_one.2 fun a b => by simp only [wl, submatrix_apply, Matrix.one_apply]; split_ifs <;> simp

variable (L : List (ℕ × ℂ)) (J : Subgroup (GL (Fin n) (v.adicCompletion k)))

variable {v L J}

end GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl
