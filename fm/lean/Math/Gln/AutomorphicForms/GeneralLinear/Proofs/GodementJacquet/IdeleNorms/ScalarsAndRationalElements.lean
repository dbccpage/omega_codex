import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ScalarRationalMembership
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem dia_mem_ZG (n : ℕ) (z : (Ad k)ˣ) : (blockScalarDiagonal n z : G k n) ∈ RationalTimesCentre k n := by
  refine Subgroup.mem_sup_right ⟨z, ?_⟩
  ext a b
  simp [blockScalarDiagonal, GeneralLinearGroup.scalar, Matrix.diagonal, Matrix.scalar]

theorem rat_mem (n : ℕ) (γ : GL (Fin n) k) : (rat γ : G k n) ∈ RationalTimesCentre k n :=
  Subgroup.mem_sup_left ⟨γ, rfl⟩

end GeneralLinearForms.GodementJacquet.ScalarRationalMembership
