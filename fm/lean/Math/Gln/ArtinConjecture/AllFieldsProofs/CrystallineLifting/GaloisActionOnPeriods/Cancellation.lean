import Mathlib
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinAllFieldsProofs.PeriodGaloisAction

variable {R : Type} [CommRing R] {n : ℕ}

theorem mem_nonZeroDivisors_of_mul_eq_zero_imp {x : R} (h : ∀ z, x * z = 0 → z = 0) : x ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff.2 ⟨h, fun z hz => h z (by rw [mul_comm]; exact hz)⟩

theorem eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero {x : R} (hx : x ∈ nonZeroDivisors R) {z : R} (h : x * z = 0) : z = 0 :=
  (mem_nonZeroDivisors_iff.1 hx).1 z h

theorem det_mem_nonZeroDivisors_of_mul_eq_smul_one {X Y : Matrix (Fin n) (Fin n) R} {c : R} (hc : c ∈ nonZeroDivisors R)
    (h : X * Y = c • (1 : Matrix (Fin n) (Fin n) R)) : Y.det ∈ nonZeroDivisors R ∧ X.det ∈ nonZeroDivisors R := by
  have hd : X.det * Y.det = c ^ n := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hcn : c ^ n ∈ nonZeroDivisors R := pow_mem hc n
  constructor
  · refine mem_nonZeroDivisors_of_mul_eq_zero_imp fun z hz => ?_
    apply eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hcn
    rw [← hd]; linear_combination X.det * hz
  · refine mem_nonZeroDivisors_of_mul_eq_zero_imp fun z hz => ?_
    apply eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hcn
    rw [← hd]; linear_combination Y.det * hz

theorem left_cancel {M X Y : Matrix (Fin n) (Fin n) R} (hM : M.det ∈ nonZeroDivisors R) (h : M * X = M * Y) :
    X = Y := by
  have e : M.adjugate * M * X = M.adjugate * M * Y := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact sub_eq_zero.1 (eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hM (by linear_combination this))

theorem right_cancel' {M X Y : Matrix (Fin n) (Fin n) R} (hM : M.det ∈ nonZeroDivisors R) (h : X * M = Y * M) :
    X = Y := by
  have e : X * M * M.adjugate = Y * M * M.adjugate := by rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_one] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact sub_eq_zero.1 (eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hM (by linear_combination this))

theorem comm_of_mul {X Y : Matrix (Fin n) (Fin n) R} {c : R} (hc : c ∈ nonZeroDivisors R)
    (h : X * Y = c • (1 : Matrix (Fin n) (Fin n) R)) : Y * X = c • (1 : Matrix (Fin n) (Fin n) R) := by
  have hY := (det_mem_nonZeroDivisors_of_mul_eq_smul_one hc h).1
  apply right_cancel' hY
  rw [Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]

end ArtinAllFieldsProofs.PeriodGaloisAction
