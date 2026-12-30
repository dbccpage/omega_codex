import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open Matrix
open scoped Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.AdelicHeight

section linfty
variable {E : Type} [SeminormedAddCommGroup E] {m m' : Type} [Fintype m] [Fintype m']

theorem row_le (A : Matrix m m' E) (i : m) : ∑ j, ‖A i j‖ ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i : m => ∑ j : m', ‖A i j‖₊) (Finset.mem_univ i)
  have h' : ((∑ j : m', ‖A i j‖₊ : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.2 h
  simpa using h'

theorem op_le (A : Matrix m m' E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ∑ j, ‖A i j‖ ≤ C) : ‖A‖ ≤ C := by
  rw [linfty_opNorm_def]
  have : (Finset.univ : Finset m).sup (fun i : m => ∑ j : m', ‖A i j‖₊) ≤ ⟨C, hC⟩ :=
    Finset.sup_le fun i _ => by
      exact NNReal.coe_le_coe.1 (by simp only [NNReal.coe_sum, coe_nnnorm]; exact h i)
  exact NNReal.coe_le_coe.2 this

theorem op_transpose (A : Matrix m m E) : ‖Aᵀ‖ ≤ Fintype.card m * ‖A‖ := by
  refine op_le _ _ (by positivity) fun j => ?_
  calc ∑ i, ‖Aᵀ j i‖ = ∑ i, ‖A i j‖ := rfl
    _ ≤ ∑ i, ∑ j', ‖A i j'‖ := Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ _i : m, ‖A‖ := Finset.sum_le_sum fun i _ => row_le A i
    _ = Fintype.card m * ‖A‖ := by simp

theorem op_blk {i l : ℕ} (A : Matrix (Fin i) (Fin i) E) (D : Matrix (Fin l) (Fin l) E) :
    ‖reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 D)‖ ≤ ‖A‖ + ‖D‖ := by
  refine op_le _ _ (by positivity) fun r => ?_
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rcases finSumFinEquiv.symm r with a | a
  · simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, norm_zero, Finset.sum_const_zero, add_zero]
    exact (row_le A a).trans (le_add_of_nonneg_right (norm_nonneg _))
  · simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero, Finset.sum_const_zero, zero_add]
    exact (row_le D a).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem op_diag [DecidableEq m] (w : m → E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖w i‖ ≤ C) : ‖diagonal w‖ ≤ C := by
  rw [linfty_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hC).2 h
end linfty

section sup
variable {K : Type} [NormedField K] {n : ℕ}

def sn (A : Matrix (Fin n) (Fin n) K) : ℝ := ‖fun p : Fin n × Fin n => A p.1 p.2‖

theorem entrySupNorm_nonneg (A : Matrix (Fin n) (Fin n) K) : 0 ≤ sn A := norm_nonneg _

theorem norm_entry_le_entrySupNorm (A : Matrix (Fin n) (Fin n) K) (a b : Fin n) : ‖A a b‖ ≤ sn A :=
  norm_le_pi_norm (fun p : Fin n × Fin n => A p.1 p.2) (a, b)

theorem entrySupNorm_le_iff {A : Matrix (Fin n) (Fin n) K} {C : ℝ} (hC : 0 ≤ C) : sn A ≤ C ↔ ∀ a b, ‖A a b‖ ≤ C := by
  rw [sn, pi_norm_le_iff_of_nonneg hC]; exact ⟨fun h a b => h (a, b), fun h p => h p.1 p.2⟩

theorem sn_transpose_eq (A : Matrix (Fin n) (Fin n) K) : sn Aᵀ = sn A :=
  le_antisymm ((entrySupNorm_le_iff (entrySupNorm_nonneg A)).2 fun a b => by simpa using norm_entry_le_entrySupNorm A b a)
    ((entrySupNorm_le_iff (entrySupNorm_nonneg _)).2 fun a b => by simpa using norm_entry_le_entrySupNorm Aᵀ b a)

theorem norm_sum_le_of_ultrametric₂ (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → K) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  revert h
  refine Finset.induction_on s (fun _ => by simpa using hC) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact (hu _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem entrySupNorm_mul_le (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (A B : Matrix (Fin n) (Fin n) K) : sn (A * B) ≤ sn A * sn B :=
  (entrySupNorm_le_iff (mul_nonneg (entrySupNorm_nonneg A) (entrySupNorm_nonneg B))).2 fun a b => by
    rw [mul_apply]
    refine norm_sum_le_of_ultrametric₂ hu _ _ (mul_nonneg (entrySupNorm_nonneg A) (entrySupNorm_nonneg B)) fun c _ => ?_
    rw [norm_mul]; exact mul_le_mul (norm_entry_le_entrySupNorm A a c) (norm_entry_le_entrySupNorm B c b) (norm_nonneg _) (entrySupNorm_nonneg A)

theorem sn_fromBlocks_le_max {i l : ℕ} (A : Matrix (Fin i) (Fin i) K) (D : Matrix (Fin l) (Fin l) K) :
    sn (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 D)) ≤ max (sn A) (sn D) :=
  (entrySupNorm_le_iff (le_max_of_le_left (entrySupNorm_nonneg A))).2 fun a b => by
    simp only [reindex_apply, submatrix_apply]
    rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b' <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero]
    · exact le_max_of_le_left (norm_entry_le_entrySupNorm A a' b')
    · exact le_max_of_le_left (entrySupNorm_nonneg A)
    · exact le_max_of_le_left (entrySupNorm_nonneg A)
    · exact le_max_of_le_right (norm_entry_le_entrySupNorm D a' b')
end sup

end GeneralLinearForms.GodementJacquet.AdelicHeight
