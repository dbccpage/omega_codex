import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetUnipotentRow
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def FirstRowOnlyMatrix (x : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a b => if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0

lemma Rw_mul (x y : Fin n → 𝕜) : FirstRowOnlyMatrix x * FirstRowOnlyMatrix y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = 0
  · subst hc; simp [FirstRowOnlyMatrix]
  · simp [FirstRowOnlyMatrix, hc]

lemma Rw_add (x y : Fin n → 𝕜) : FirstRowOnlyMatrix (x + y) = FirstRowOnlyMatrix x + FirstRowOnlyMatrix y := by
  ext a b
  by_cases ha : a = 0
  · subst ha
    refine Fin.cases ?_ (fun j => ?_) b <;> simp [FirstRowOnlyMatrix]
  · simp [FirstRowOnlyMatrix, ha]

lemma unipotentRow_val (x : Fin n → 𝕜) : (ur x).val = 1 + FirstRowOnlyMatrix x := by
  have hM : (of fun a b : Fin (n + 1) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) = 1 + FirstRowOnlyMatrix x := by
    ext a b; simp [FirstRowOnlyMatrix, Matrix.one_apply]
  have hu : IsUnit (of fun a b : Fin (n + 1) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) := by
    rw [hM]
    refine ⟨⟨1 + FirstRowOnlyMatrix x, 1 - FirstRowOnlyMatrix x, ?_, ?_⟩, rfl⟩
    · rw [add_mul, mul_sub, mul_sub, Rw_mul]; simp
    · rw [sub_mul, mul_add, mul_add, Rw_mul]; simp
  unfold ur gm
  rw [dif_pos hu]
  exact hM

lemma mul_permMatrix_inv_apply₄ (π : Equiv.Perm (Fin n)) (g : GL (Fin n) 𝕜) (a b : Fin n) : (g * (pm π)⁻¹).val a b = g.val a (π b) := by
  have : ((pm π : GL (Fin n) 𝕜)⁻¹).val = (1 : Matrix _ _ 𝕜).submatrix (Equiv.refl _) π := rfl
  rw [Units.val_mul, this, Matrix.mul_apply]
  simp [Matrix.one_apply]

lemma permMatrix_mul_val_apply₂ (π : Equiv.Perm (Fin n)) (g : GL (Fin n) 𝕜) (a b : Fin n) : (pm π * g).val a b = g.val (π a) b := by
  have : (pm π : GL (Fin n) 𝕜).val = (1 : Matrix _ _ 𝕜).submatrix π (Equiv.refl _) := rfl
  rw [Units.val_mul, this, Matrix.mul_apply]
  simp [Matrix.one_apply]

theorem main : FirstRowUnipotentEntries := by
  intro 𝕜 _ n
  have hmul : ∀ x y : Fin n → 𝕜, ur x * ur y = ur (x + y) := by
    intro x y
    apply Units.ext
    rw [Units.val_mul, unipotentRow_val, unipotentRow_val, unipotentRow_val, Rw_add, add_mul, mul_add, mul_add, Rw_mul]
    simp [add_assoc, add_comm (FirstRowOnlyMatrix y)]
  refine ⟨?_, hmul, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b
    rw [unipotentRow_val]; simp [FirstRowOnlyMatrix, Matrix.one_apply]
  · intro x
    apply inv_eq_of_mul_eq_one_right
    rw [hmul]
    apply Units.ext
    rw [unipotentRow_val]
    have : FirstRowOnlyMatrix (x + -x) = (0 : Matrix _ _ 𝕜) := by
      ext a b
      by_cases ha : a = 0
      · subst ha; refine Fin.cases ?_ (fun j => ?_) b <;> simp [FirstRowOnlyMatrix]
      · simp [FirstRowOnlyMatrix, ha]
    rw [this]; simp
  · intro g a b
    unfold sg
    rw [mul_permMatrix_inv_apply₄, finRotate_succ_apply, Fin.coeSucc_eq_succ]
  · intro g a
    unfold sg
    rw [mul_permMatrix_inv_apply₄, finRotate_succ_apply, Fin.last_add_one]
  · intro g a b
    unfold sg
    rw [permMatrix_mul_val_apply₂, finRotate_succ_apply, Fin.coeSucc_eq_succ]
  · intro g b
    unfold sg
    rw [permMatrix_mul_val_apply₂, finRotate_succ_apply, Fin.last_add_one]

end GeneralLinearForms.Proofs₂.JacquetUnipotentRow
