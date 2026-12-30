import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.TriangularParts
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {R : Type} [CommRing R] {e : ℕ}

theorem IsUpperOffBlock.diag {Y : Mat n R} (hY : IsUpperOffBlock e Y) (i) : Y i i = 0 := hY i i (by omega)
theorem IsLowerOffBlock.diag {Y : Mat n R} (hY : IsLowerOffBlock e Y) (i) : Y i i = 0 := hY i i (by omega)
theorem IsUpperOffBlock.sub_diag {Y : Mat n R} (hY : IsUpperOffBlock e Y) (j : Fin n) : Y j.succ j.castSucc = 0 :=
  hY _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
theorem IsLowerOffBlock.super_diag {Y : Mat n R} (hY : IsLowerOffBlock e Y) (j : Fin n) : Y j.castSucc j.succ = 0 :=
  hY _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)

theorem mul_mk_of_isUpperOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock e Y) (w : Fin n → R) : x * MatrixVectorAlgebra.mk Y w =
    MatrixVectorAlgebra.mk (Up x * Y) (fun j => x.y j.succ j.castSucc * Y j.castSucc j.succ + x.y j.succ j.succ * w j) :=
  MatrixVectorAlgebra.ext (mul_mk_y_of_isUpperOffBlock x hY w) fun j => by simp [MatrixVectorAlgebra.mul_u, hY.diag]
theorem mk_mul_of_isUpperOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock e Y) (w : Fin n → R) : MatrixVectorAlgebra.mk Y w * x =
    MatrixVectorAlgebra.mk (Y * Up x) (fun j => w j * x.y j.succ j.succ) :=
  MatrixVectorAlgebra.ext (mk_mul_y_of_isUpperOffBlock x hY w) fun j => by simp [MatrixVectorAlgebra.mul_u, hY.diag, hY.sub_diag]
theorem mul_mk_of_isLowerOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) (w : Fin n → R) : x * MatrixVectorAlgebra.mk Y w =
    MatrixVectorAlgebra.mk (Lo x * Y) (fun j => x.y j.succ j.succ * w j) :=
  MatrixVectorAlgebra.ext (mul_mk_y_of_isLowerOffBlock x hY w) fun j => by simp [MatrixVectorAlgebra.mul_u, hY.diag, hY.super_diag]
theorem mk_mul_of_isLowerOffBlock (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) (w : Fin n → R) : MatrixVectorAlgebra.mk Y w * x =
    MatrixVectorAlgebra.mk (Y * Lo x) (fun j => Y j.succ j.castSucc * x.y j.castSucc j.succ + w j * x.y j.succ j.succ) :=
  MatrixVectorAlgebra.ext (mk_mul_y_of_isLowerOffBlock x hY w) fun j => by simp [MatrixVectorAlgebra.mul_u, hY.diag]

theorem Lo_mul_corner (x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) (j : Fin n) :
    (Lo x * Y) j.succ j.castSucc = x.y j.succ j.succ * Y j.succ j.castSucc := by
  rw [Matrix.mul_apply, sum_eq_single j.succ (fun m _ hm => ?_) (by simp), Lo_apply, if_pos le_rfl]
  rw [Lo_apply]
  split_ifs with h
  · rw [hY m _ (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, ne_eq, Fin.ext_iff] at h hm ⊢; omega)]; ring
  · ring

theorem mul_mk_mul_of_isUpperOffBlock (x' x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsUpperOffBlock e Y) : x' * MatrixVectorAlgebra.mk Y 0 * x =
    MatrixVectorAlgebra.mk (Up x' * Y * Up x) (fun j => x'.y j.succ j.castSucc * Y j.castSucc j.succ * x.y j.succ j.succ) := by
  rw [mul_mk_of_isUpperOffBlock x' hY, mk_mul_of_isUpperOffBlock x (isUpperOffBlock_upper_mul x' hY)]
  congr 1; funext j; simp

theorem mul_mk_mul_of_isLowerOffBlock (x' x : MatrixVectorAlgebra n R) {Y : Mat n R} (hY : IsLowerOffBlock e Y) : x' * MatrixVectorAlgebra.mk Y 0 * x =
    MatrixVectorAlgebra.mk (Lo x' * Y * Lo x) (fun j => x'.y j.succ j.succ * Y j.succ j.castSucc * x.y j.castSucc j.succ) := by
  rw [mul_mk_of_isLowerOffBlock x' hY, mk_mul_of_isLowerOffBlock x (isLowerOffBlock_lower_mul x' hY)]
  congr 1; funext j; rw [Lo_mul_corner x' hY]; simp

theorem mul_mk_zero (x : MatrixVectorAlgebra n R) (w : Fin n → R) : x * MatrixVectorAlgebra.mk 0 w = MatrixVectorAlgebra.mk 0 (fun j => x.y j.succ j.succ * w j) :=
  MatrixVectorAlgebra.ext (by simp) fun j => by simp [MatrixVectorAlgebra.mul_u]
theorem mk_zero_mul (x : MatrixVectorAlgebra n R) (w : Fin n → R) : MatrixVectorAlgebra.mk 0 w * x = MatrixVectorAlgebra.mk 0 (fun j => w j * x.y j.succ j.succ) :=
  MatrixVectorAlgebra.ext (by simp) fun j => by simp [MatrixVectorAlgebra.mul_u]

theorem mul_mk_zero_mul (x' x : MatrixVectorAlgebra n R) (w : Fin n → R) : x' * MatrixVectorAlgebra.mk 0 w * x =
    MatrixVectorAlgebra.mk 0 (fun j => x'.y j.succ j.succ * w j * x.y j.succ j.succ) := by
  rw [mul_mk_zero, mk_zero_mul]

theorem εH_mul_sub (x : MatrixVectorAlgebra n R) : MatrixVectorAlgebra.mk (εH e) 0 * x - x * MatrixVectorAlgebra.mk (εH e) 0 = MatrixVectorAlgebra.mk (lowerOffBlockPart e x.y - upperOffBlockPart e x.y) 0 := by
  refine MatrixVectorAlgebra.ext ?_ fun j => ?_
  · ext i l
    simp only [MatrixVectorAlgebra.sub_y, MatrixVectorAlgebra.mul_y, orderMul_apply, MatrixVectorAlgebra.mk_y, εH, Matrix.sub_apply, lowerOffBlockPart, upperOffBlockPart, of_apply, diagonal_apply]
    rw [sum_eq_single i (fun m _ hm => by simp [hm.symm]) (by simp), sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
    simp only [cst_left, cst_right, if_true, one_mul, mul_one]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · simp only [MatrixVectorAlgebra.sub_u, Pi.sub_apply, MatrixVectorAlgebra.mul_u, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.mk_u, εH, diagonal_apply, MatrixVectorAlgebra.mk_u, Pi.zero_apply]
    have h1 : (j.succ = j.castSucc) = False := by simp [Fin.ext_iff]
    have h2 : (j.castSucc = j.succ) = False := by simp [Fin.ext_iff]
    simp [h1, h2]

theorem conjεH (x' x : MatrixVectorAlgebra n R) (hx : x' * x = 1) : x' * MatrixVectorAlgebra.mk (εH e) 0 * x - MatrixVectorAlgebra.mk (εH e) 0 =
    MatrixVectorAlgebra.mk (Lo x' * lowerOffBlockPart e x.y - Up x' * upperOffBlockPart e x.y)
      (fun j => -(x'.y j.succ j.castSucc * upperOffBlockPart e x.y j.castSucc j.succ)) := by
  have : x' * MatrixVectorAlgebra.mk (εH e) 0 * x - MatrixVectorAlgebra.mk (εH e) 0 = x' * (MatrixVectorAlgebra.mk (εH e) 0 * x - x * MatrixVectorAlgebra.mk (εH e) 0) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hx, one_mul]
  rw [this, εH_mul_sub]
  have hs : MatrixVectorAlgebra.mk (lowerOffBlockPart e x.y - upperOffBlockPart e x.y) (0 : Fin n → R) = MatrixVectorAlgebra.mk (lowerOffBlockPart e x.y) 0 - MatrixVectorAlgebra.mk (upperOffBlockPart e x.y) 0 :=
    MatrixVectorAlgebra.ext (by simp) fun j => by simp
  rw [hs, mul_sub, mul_mk_of_isLowerOffBlock x' (isLowerOffBlock_lowerOffBlockPart _), mul_mk_of_isUpperOffBlock x' (isUpperOffBlock_upperOffBlockPart _)]
  refine MatrixVectorAlgebra.ext (by simp) fun j => by simp

theorem upperOffBlockPart_mul (x y : MatrixVectorAlgebra n R) : upperOffBlockPart e (x * y).y = Up x * upperOffBlockPart e y.y + upperOffBlockPart e x.y * Up y := by
  ext i l
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
  by_cases h : i.1 ≤ e ∧ e < l.1
  · simp only [upperOffBlockPart, of_apply, if_pos h, MatrixVectorAlgebra.mul_y, orderMul_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [cst_zero, Up_apply, Up_apply]
    by_cases hm : m.1 ≤ e
    · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ i ≤ m := by simp only [Fin.le_def]; omega
      simp only [this, hm, true_and, show e < l.1 from h.2, if_true, show ¬ e < m.1 by omega, and_false, if_false]
      split_ifs <;> ring
    · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ m ≤ l := by simp only [Fin.le_def]; omega
      simp only [this, hm, false_and, if_false, show i.1 ≤ e from h.1, true_and, show e < m.1 by omega, if_true]
      split_ifs <;> ring
  · rw [show upperOffBlockPart e (x * y).y i l = 0 by simp [upperOffBlockPart, h]]
    symm
    refine sum_eq_zero fun m _ => ?_
    simp only [Up_apply, upperOffBlockPart, of_apply]
    split_ifs <;> first | ring1 | (exfalso; (try simp only [Fin.le_def] at *); omega)

theorem lowerOffBlockPart_mul (x y : MatrixVectorAlgebra n R) : lowerOffBlockPart e (x * y).y = Lo x * lowerOffBlockPart e y.y + lowerOffBlockPart e x.y * Lo y := by
  ext i l
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
  by_cases h : e < i.1 ∧ l.1 ≤ e
  · simp only [lowerOffBlockPart, of_apply, if_pos h, MatrixVectorAlgebra.mul_y, orderMul_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [cst_zero, Lo_apply, Lo_apply]
    by_cases hm : e < m.1
    · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ m ≤ i := by simp only [Fin.le_def]; omega
      simp only [this, hm, true_and, show l.1 ≤ e from h.2, if_true, show ¬ m.1 ≤ e by omega, and_false, if_false]
      split_ifs <;> ring
    · have : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔ l ≤ m := by simp only [Fin.le_def]; omega
      simp only [this, hm, false_and, if_false, show e < i.1 from h.1, true_and, show m.1 ≤ e by omega, if_true]
      split_ifs <;> ring
  · rw [show lowerOffBlockPart e (x * y).y i l = 0 by simp [lowerOffBlockPart, h]]
    symm
    refine sum_eq_zero fun m _ => ?_
    simp only [Lo_apply, lowerOffBlockPart, of_apply]
    split_ifs <;> first | ring1 | (exfalso; (try simp only [Fin.le_def] at *); omega)

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
