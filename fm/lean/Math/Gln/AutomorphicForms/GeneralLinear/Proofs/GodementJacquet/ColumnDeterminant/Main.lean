import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ColumnDeterminant.ConjugationInvariance

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion

variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

theorem entry (E : Fin n → Fin n → R) (y : GL (Fin n) ℂ) (u : ℂ) (k a b : Fin n) :
    (∑ c, ∑ d, (y.inv c a * y.val b d) • E c d) + (if a = b then algebraMap ℂ R (u + ((n : ℂ) - 1) / 2 - k.val) else 0)
      = ∑ c, ∑ d, (y.inv c a * y.val b d) • ShiftedMatrixEntry E u k c d := by
  simp only [ShiftedMatrixEntry, smul_add, Finset.sum_add_distrib]
  congr 1
  have h1 : ∀ c, ∑ d, (y.inv c a * y.val b d) • (if c = d then algebraMap ℂ R (u + ((n : ℂ) - 1) / 2 - k.val) else 0)
      = (y.val b c * y.inv c a) • algebraMap ℂ R (u + ((n : ℂ) - 1) / 2 - k.val) := by
    intro c
    simp [mul_comm]
  simp only [h1]
  rw [← Finset.sum_smul, ← Matrix.mul_apply, y.val_inv, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem capelliDeterminant_eq (E : Fin n → Fin n → R) (u : ℂ) : capelliDeterminant E u = F (ShiftedMatrixEntry E u) id id := rfl

theorem main : ColumnDeterminantConjInvariant := by
  intro R _ _ n E y hE u
  rw [capelliDeterminant_eq E u, ← calc1 (adj_Mu E u hE) y.val y.inv (by rw [← Matrix.det_mul, y.inv_val, Matrix.det_one])]
  unfold capelliDeterminant
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 3
  funext k
  exact entry E y u k (σ k) k

end GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion
