import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PermutationMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {K : Type} [NormedField K] {n : ℕ}

def pg (σ : Equiv.Perm (Fin n)) : GL (Fin n) K :=
  ⟨σ.permMatrix K, σ⁻¹.permMatrix K, by rw [← Matrix.permMatrix_mul]; simp, by rw [← Matrix.permMatrix_mul]; simp⟩

lemma pg_mul_val_eq_submatrix (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) K) : (pg σ * g).val = g.val.submatrix σ id := by
  show σ.permMatrix K * g.val = _
  exact PEquiv.toMatrix_toPEquiv_mul σ g.val

lemma pg_val_eq_submatrix_one (σ : Equiv.Perm (Fin n)) : (pg σ : GL (Fin n) K).val = (1 : Matrix (Fin n) (Fin n) K).submatrix σ id := by
  have := pg_mul_val_eq_submatrix σ (1 : GL (Fin n) K)
  simpa using this

lemma pg_mul_dg (σ : Equiv.Perm (Fin n)) (t : Fin n → Kˣ) : pg σ * dg t = dg (t ∘ σ) * pg σ := by
  apply Units.ext
  rw [pg_mul_val_eq_submatrix]
  show _ = (dg (t ∘ σ)).val * (pg σ).val
  rw [pg_val_eq_submatrix_one]
  ext i j
  simp [dg, Matrix.diagonal_apply, Matrix.one_apply]

lemma uni_one : Uni (1 : GL (Fin n) K) := fun a b _ => by simp [Matrix.one_apply]

end GeneralLinearForms.GodementJacquet.PermutationMatrices
