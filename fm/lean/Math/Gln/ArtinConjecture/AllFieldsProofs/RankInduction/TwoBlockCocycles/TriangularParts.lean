import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {R : Type} [CommRing R]

theorem wt_zero' (i l : Fin (n + 1)) : wt (0 : Fin n → R) i l = if i ≤ l then 1 else 0 := by
  split_ifs with h
  · exact wt_of_le _ h
  · refine prod_eq_zero (mem_univ ⟨l.1, by simp only [Fin.le_def] at h; omega⟩) ?_
    rw [if_pos (by simp only [Fin.le_def] at h; dsimp only; omega)]; rfl

def Up (x : MatrixVectorAlgebra n R) : Mat n R := toMat 0 x.y
def Lo (x : MatrixVectorAlgebra n R) : Mat n R := (toMat 0 x.yᵀ)ᵀ

theorem Up_apply (x : MatrixVectorAlgebra n R) (i l) : Up x i l = if i ≤ l then x.y i l else 0 := by
  simp [Up, toMat_apply, wt_zero']
theorem Lo_apply (x : MatrixVectorAlgebra n R) (i l) : Lo x i l = if l ≤ i then x.y i l else 0 := by
  simp [Lo, toMat_apply, wt_zero']
theorem Up_mul (x y : MatrixVectorAlgebra n R) : Up (x * y) = Up x * Up y := by
  simp only [Up, MatrixVectorAlgebra.mul_y, toMat_orderMul]
theorem Lo_mul (x y : MatrixVectorAlgebra n R) : Lo (x * y) = Lo x * Lo y := by
  simp only [Lo, MatrixVectorAlgebra.mul_y, orderMul_transpose, toMat_orderMul, transpose_mul]
@[simp] theorem Up_one : Up (1 : MatrixVectorAlgebra n R) = 1 := by simp [Up]
@[simp] theorem Lo_one : Lo (1 : MatrixVectorAlgebra n R) = 1 := by simp [Lo]
theorem Up_diag (x : MatrixVectorAlgebra n R) (i) : Up x i i = x.y i i := by simp [Up_apply]
theorem Lo_diag (x : MatrixVectorAlgebra n R) (i) : Lo x i i = x.y i i := by simp [Lo_apply]

variable (e : ℕ)
def IsUpperOffBlock (Y : Mat n R) : Prop := ∀ i l, ¬ (i.1 ≤ e ∧ e < l.1) → Y i l = 0
def IsLowerOffBlock (Y : Mat n R) : Prop := ∀ i l, ¬ (e < i.1 ∧ l.1 ≤ e) → Y i l = 0
def upperOffBlockPart (Y : Mat n R) : Mat n R := of fun i l => if i.1 ≤ e ∧ e < l.1 then Y i l else 0
def lowerOffBlockPart (Y : Mat n R) : Mat n R := of fun i l => if e < i.1 ∧ l.1 ≤ e then Y i l else 0
def εH : Mat n R := diagonal fun i => if e < i.1 then 1 else 0
variable {e}

theorem isUpperOffBlock_upperOffBlockPart (Y : Mat n R) : IsUpperOffBlock e (upperOffBlockPart e Y) := fun i l h => by simp [upperOffBlockPart, h]
theorem isLowerOffBlock_lowerOffBlockPart (Y : Mat n R) : IsLowerOffBlock e (lowerOffBlockPart e Y) := fun i l h => by simp [lowerOffBlockPart, h]

theorem mul_mk_y_of_isUpperOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock e Y) (w) : (x * MatrixVectorAlgebra.mk Y w).y = Up x * Y := by
  ext i l
  rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [cst_zero, Up_apply, MatrixVectorAlgebra.mk_y]
  by_cases h : m.1 ≤ e ∧ e < l.1
  · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ i ≤ m := by simp only [Fin.le_def]; omega
    simp only [this]; split_ifs <;> ring
  · rw [hY m l h]; ring
theorem mk_mul_y_of_isUpperOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock e Y) (w) : (MatrixVectorAlgebra.mk Y w * x).y = Y * Up x := by
  ext i l
  rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [cst_zero, Up_apply, MatrixVectorAlgebra.mk_y]
  by_cases h : i.1 ≤ e ∧ e < m.1
  · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ m ≤ l := by simp only [Fin.le_def]; omega
    simp only [this]; split_ifs <;> ring
  · rw [hY i m h]; ring
theorem mul_mk_y_of_isLowerOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) (w) : (x * MatrixVectorAlgebra.mk Y w).y = Lo x * Y := by
  ext i l
  rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [cst_zero, Lo_apply, MatrixVectorAlgebra.mk_y]
  by_cases h : e < m.1 ∧ l.1 ≤ e
  · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ m ≤ i := by simp only [Fin.le_def]; omega
    simp only [this]; split_ifs <;> ring
  · rw [hY m l h]; ring
theorem mk_mul_y_of_isLowerOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) (w) : (MatrixVectorAlgebra.mk Y w * x).y = Y * Lo x := by
  ext i l
  rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [cst_zero, Lo_apply, MatrixVectorAlgebra.mk_y]
  by_cases h : e < i.1 ∧ m.1 ≤ e
  · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ l ≤ m := by simp only [Fin.le_def]; omega
    simp only [this]; split_ifs <;> ring
  · rw [hY i m h]; ring

theorem isUpperOffBlock_upper_mul (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock e Y) : IsUpperOffBlock e (Up x * Y) := fun i l h => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  rw [Up_apply]
  by_cases hm : m.1 ≤ e ∧ e < l.1
  · rw [if_neg (by simp only [Fin.le_def]; omega)]; ring
  · rw [hY m l hm]; ring
theorem isUpperOffBlock_mul_upper (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock e Y) : IsUpperOffBlock e (Y * Up x) := fun i l h => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  rw [Up_apply]
  by_cases hm : i.1 ≤ e ∧ e < m.1
  · rw [if_neg (by simp only [Fin.le_def]; omega)]; ring
  · rw [hY i m hm]; ring
theorem isLowerOffBlock_lower_mul (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) : IsLowerOffBlock e (Lo x * Y) := fun i l h => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  rw [Lo_apply]
  by_cases hm : e < m.1 ∧ l.1 ≤ e
  · rw [if_neg (by simp only [Fin.le_def]; omega)]; ring
  · rw [hY m l hm]; ring
theorem isLowerOffBlock_mul_lower (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) : IsLowerOffBlock e (Y * Lo x) := fun i l h => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  rw [Lo_apply]
  by_cases hm : e < i.1 ∧ m.1 ≤ e
  · rw [if_neg (by simp only [Fin.le_def]; omega)]; ring
  · rw [hY i m hm]; ring

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
