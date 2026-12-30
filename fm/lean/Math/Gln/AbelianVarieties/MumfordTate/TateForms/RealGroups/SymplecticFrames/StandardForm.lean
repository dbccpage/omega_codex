import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix

namespace MumfordTateTateForms

variable {g n : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

section
variable {R : Type} [CommRing R]

@[simp] theorem symplecticMatrix_castAdd_castAdd (i j : Fin g) : StandardAlternatingMatrix₂ R g (Fin.castAdd g i) (Fin.castAdd g j) = 0 := by
  simp [StandardAlternatingMatrix₂]
@[simp] theorem symplecticMatrix_castAdd_natAdd (i j : Fin g) :
    StandardAlternatingMatrix₂ R g (Fin.castAdd g i) (Fin.natAdd g j) = (1 : Mat R g) i j := by
  simp [StandardAlternatingMatrix₂]
@[simp] theorem symplecticMatrix_natAdd_castAdd (i j : Fin g) :
    StandardAlternatingMatrix₂ R g (Fin.natAdd g i) (Fin.castAdd g j) = -(1 : Mat R g) i j := by
  simp [StandardAlternatingMatrix₂]
@[simp] theorem symplecticMatrix_natAdd_natAdd (i j : Fin g) : StandardAlternatingMatrix₂ R g (Fin.natAdd g i) (Fin.natAdd g j) = 0 := by
  simp [StandardAlternatingMatrix₂]

variable {m : Type} [Fintype m]

theorem mul_symplecticMatrix_castAdd (P : Matrix m (Fin (g + g)) R) (x : m) (j : Fin g) :
    (P * StandardAlternatingMatrix₂ R g) x (Fin.castAdd g j) = -P x (Fin.natAdd g j) := by
  simp [mul_apply, Fin.sum_univ_add, one_apply]
theorem mul_symplecticMatrix_natAdd (P : Matrix m (Fin (g + g)) R) (x : m) (j : Fin g) :
    (P * StandardAlternatingMatrix₂ R g) x (Fin.natAdd g j) = P x (Fin.castAdd g j) := by
  simp [mul_apply, Fin.sum_univ_add, one_apply]
theorem symplecticMatrix_mul_castAdd (M : Matrix (Fin (g + g)) m R) (i : Fin g) (y : m) :
    (StandardAlternatingMatrix₂ R g * M) (Fin.castAdd g i) y = M (Fin.natAdd g i) y := by
  simp [mul_apply, Fin.sum_univ_add, one_apply]
theorem symplecticMatrix_mul_natAdd (M : Matrix (Fin (g + g)) m R) (i : Fin g) (y : m) :
    (StandardAlternatingMatrix₂ R g * M) (Fin.natAdd g i) y = -M (Fin.castAdd g i) y := by
  simp [mul_apply, Fin.sum_univ_add, one_apply]

theorem mul_symplecticMatrix_mul_transpose (P Q : Matrix (Fin g) (Fin (g + g)) R) :
    P * StandardAlternatingMatrix₂ R g * Qᵀ = -(P.submatrix id (Fin.natAdd g) * (Q.submatrix id (Fin.castAdd g))ᵀ) +
      P.submatrix id (Fin.castAdd g) * (Q.submatrix id (Fin.natAdd g))ᵀ := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add]
  simp only [mul_symplecticMatrix_castAdd, mul_symplecticMatrix_natAdd]
  simp [mul_apply, Finset.sum_neg_distrib]
end

theorem mul_symplecticMatrix_mul_conjTranspose (P Q : Matrix (Fin g) (Fin (g + g)) ℂ) :
    P * StandardAlternatingMatrix₂ ℂ g * Qᴴ = -(P.submatrix id (Fin.natAdd g) * (Q.submatrix id (Fin.castAdd g))ᴴ) +
      P.submatrix id (Fin.castAdd g) * (Q.submatrix id (Fin.natAdd g))ᴴ := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add]
  simp only [mul_symplecticMatrix_castAdd, mul_symplecticMatrix_natAdd]
  simp [mul_apply, Finset.sum_neg_distrib, conjTranspose_apply]

@[simp] theorem periodMatrix_castAdd (Ω : Mat ℂ g) (i k : Fin g) : NormalizedPeriodMatrix Ω i (Fin.castAdd g k) = Ω i k := by
  simp [NormalizedPeriodMatrix]
@[simp] theorem periodMatrix_natAdd (Ω : Mat ℂ g) (i k : Fin g) :
    NormalizedPeriodMatrix Ω i (Fin.natAdd g k) = (1 : Mat ℂ g) i k := by
  simp only [NormalizedPeriodMatrix, of_apply, Fin.append_right, one_apply, Pi.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

theorem mul_periodMatrix_castAdd {m : Type} [Fintype m] (M : Matrix m (Fin g) ℂ) (Ω : Mat ℂ g) (x : m)
    (k : Fin g) : (M * NormalizedPeriodMatrix Ω) x (Fin.castAdd g k) = (M * Ω) x k := by
  simp [mul_apply]
theorem mul_periodMatrix_natAdd {m : Type} [Fintype m] (M : Matrix m (Fin g) ℂ) (Ω : Mat ℂ g) (x : m)
    (k : Fin g) : (M * NormalizedPeriodMatrix Ω) x (Fin.natAdd g k) = M x k := by
  simp [mul_apply, one_apply]

theorem submatrix_mul_periodMatrix_castAdd {m : Type} [Fintype m] (M : Matrix m (Fin g) ℂ) (Ω : Mat ℂ g) :
    (M * NormalizedPeriodMatrix Ω).submatrix id (Fin.castAdd g) = M * Ω := by
  ext x k; exact mul_periodMatrix_castAdd M Ω x k
theorem submatrix_mul_periodMatrix_natAdd {m : Type} [Fintype m] (M : Matrix m (Fin g) ℂ) (Ω : Mat ℂ g) :
    (M * NormalizedPeriodMatrix Ω).submatrix id (Fin.natAdd g) = M := by
  ext x k; exact mul_periodMatrix_natAdd M Ω x k

theorem submatrix_id_mul_complex {m l : Type} [Fintype m] (A : Matrix l m ℂ) (X : Matrix m (Fin (g + g)) ℂ)
    (f : Fin g → Fin (g + g)) : (A * X).submatrix id f = A * X.submatrix id f := by
  ext; simp [mul_apply]

theorem basePeriodMatrix_mul_symplecticMatrix_eq_I_smul : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * StandardAlternatingMatrix₂ ℂ g = I • NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) := by
  ext i j
  induction j using Fin.addCases with
  | left k =>
    rw [mul_symplecticMatrix_castAdd]
    simp only [periodMatrix_natAdd, Matrix.smul_apply, periodMatrix_castAdd, one_apply, smul_eq_mul]
    split_ifs <;> simp
  | right k =>
    rw [mul_symplecticMatrix_natAdd]
    simp

theorem basePeriodMatrix_mul_transpose :
    NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)))ᵀ = 0 := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add]
  simp only [transpose_apply, periodMatrix_castAdd, periodMatrix_natAdd, Matrix.smul_apply, one_apply, smul_eq_mul,
    Matrix.zero_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem basePeriodMatrix_mul_conjTranspose :
    NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)))ᴴ = (2 : ℂ) • (1 : Mat ℂ g) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add]
  simp only [conjTranspose_apply, periodMatrix_castAdd, periodMatrix_natAdd, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]

theorem complexify_mul_eq (s t : Mat ℝ n) : cx (s * t) = cx s * cx t := by
  ext; simp [cx, mul_apply]
theorem complexify_one_eq : cx (1 : Mat ℝ n) = 1 := by
  ext i j; by_cases h : i = j <;> simp [cx, one_apply, h]
theorem complexify_sub_eq (s t : Mat ℝ n) : cx (s - t) = cx s - cx t := by
  ext; simp [cx]
theorem complexify_transpose (s : Mat ℝ n) : (cx s)ᵀ = cx sᵀ := by
  ext; simp [cx]
theorem complexify_conjTranspose (s : Mat ℝ n) : (cx s)ᴴ = cx sᵀ := by
  ext; simp [cx, conjTranspose_apply]
theorem complexify_symplecticMatrix_eq : cx (StandardAlternatingMatrix₂ ℝ g) = StandardAlternatingMatrix₂ ℂ g := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [cx, one_apply] <;>
    split_ifs <;> simp

end MumfordTateTateForms
