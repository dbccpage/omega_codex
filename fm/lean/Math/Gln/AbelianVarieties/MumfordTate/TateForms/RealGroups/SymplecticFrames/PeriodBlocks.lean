import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.MatrixSquareRoot

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem complexify_mul₂ (M N : Mat ℝ n) : cx (M * N) = cx M * cx N := by
  show (M * N).map Complex.ofRealHom = M.map Complex.ofRealHom * N.map Complex.ofRealHom
  exact Matrix.map_mul

theorem complexify_one : cx (1 : Mat ℝ n) = 1 := by
  ext i j; simp [-Fin.natAdd_eq_addNat, cx, one_apply, apply_ite]

theorem complexify_sub (M N : Mat ℝ n) : cx (M - N) = cx M - cx N := by
  ext i j; simp [-Fin.natAdd_eq_addNat, cx]

theorem matrix_eq_re_add_I_smul_im (Ω : Mat ℂ g) : Ω = cx (Ω.map re) + I • cx (Ω.map im) := by
  ext i j; apply Complex.ext <;> simp [-Fin.natAdd_eq_addNat, cx]

theorem periodMatrix_submatrix_castAdd (Ω : Mat ℂ g) : (NormalizedPeriodMatrix Ω).submatrix id (Fin.castAdd g) = Ω := by
  ext i j; simp [-Fin.natAdd_eq_addNat, NormalizedPeriodMatrix]

theorem periodMatrix_submatrix_natAdd (Ω : Mat ℂ g) : (NormalizedPeriodMatrix Ω).submatrix id (Fin.natAdd g) = 1 := by
  ext i j; simp [-Fin.natAdd_eq_addNat, NormalizedPeriodMatrix, Pi.single_apply, one_apply, eq_comm]

theorem matrix_ext_column_blocks {S a : Type} (Q Q' : Matrix a (Fin (g + g)) S)
    (h1 : Q.submatrix id (Fin.castAdd g) = Q'.submatrix id (Fin.castAdd g))
    (h2 : Q.submatrix id (Fin.natAdd g) = Q'.submatrix id (Fin.natAdd g)) : Q = Q' := by
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa using congrArg (fun X => X i k) h1
  · simpa using congrArg (fun X => X i k) h2

theorem submatrix_id_mul_columns {S a b c : Type} [CommRing S] [Fintype b] (N : Matrix a b S)
    (Q : Matrix b c S) {d : Type} (f : d → c) : (N * Q).submatrix id f = N * Q.submatrix id f := by
  ext i j; simp [-Fin.natAdd_eq_addNat, mul_apply]

theorem mul_eq_add_column_row_blocks {S a b : Type} [CommRing S] (M : Matrix a (Fin (g + g)) S)
    (N : Matrix (Fin (g + g)) b S) :
    M * N = M.submatrix id (Fin.castAdd g) * N.submatrix (Fin.castAdd g) id +
      M.submatrix id (Fin.natAdd g) * N.submatrix (Fin.natAdd g) id := by
  ext i j; simp [-Fin.natAdd_eq_addNat, mul_apply, Fin.sum_univ_add]

theorem submatrix_mul_symplecticMatrix_castAdd {S a : Type} [CommRing S] (M : Matrix a (Fin (g + g)) S) :
    (M * StandardAlternatingMatrix₂ S g).submatrix id (Fin.castAdd g) = -M.submatrix id (Fin.natAdd g) := by
  ext i j; simp [-Fin.natAdd_eq_addNat, mul_apply, Fin.sum_univ_add, StandardAlternatingMatrix₂, one_apply]

theorem submatrix_mul_symplecticMatrix_natAdd {S a : Type} [CommRing S] (M : Matrix a (Fin (g + g)) S) :
    (M * StandardAlternatingMatrix₂ S g).submatrix id (Fin.natAdd g) = M.submatrix id (Fin.castAdd g) := by
  ext i j; simp [-Fin.natAdd_eq_addNat, mul_apply, Fin.sum_univ_add, StandardAlternatingMatrix₂, one_apply]

theorem symplecticMatrix_form_eq_column_blocks {S a b : Type} [CommRing S] (M : Matrix a (Fin (g + g)) S)
    (N : Matrix b (Fin (g + g)) S) :
    M * StandardAlternatingMatrix₂ S g * Nᵀ = M.submatrix id (Fin.castAdd g) * (N.submatrix id (Fin.natAdd g))ᵀ -
      M.submatrix id (Fin.natAdd g) * (N.submatrix id (Fin.castAdd g))ᵀ := by
  rw [mul_eq_add_column_row_blocks (M * StandardAlternatingMatrix₂ S g) Nᵀ, submatrix_mul_symplecticMatrix_castAdd, submatrix_mul_symplecticMatrix_natAdd]
  simp only [transpose_submatrix, Matrix.neg_mul]
  abel

theorem periodMatrix_mul_symplecticMatrix_mul_transpose (Ω : Mat ℂ g) : NormalizedPeriodMatrix Ω * StandardAlternatingMatrix₂ ℂ g * (NormalizedPeriodMatrix Ω)ᵀ = Ω - Ωᵀ := by
  rw [symplecticMatrix_form_eq_column_blocks, periodMatrix_submatrix_castAdd, periodMatrix_submatrix_natAdd]; simp

noncomputable def periodBlockFst (T : Mat ℂ (g + g)) : Mat ℂ g :=
  (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T).submatrix id (Fin.castAdd g)
noncomputable def periodBlockSnd (T : Mat ℂ (g + g)) : Mat ℂ g :=
  (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T).submatrix id (Fin.natAdd g)

theorem period_eq_inv_periodBlockSnd_mul (T : Mat ℂ (g + g)) : per T = (periodBlockSnd T)⁻¹ * periodBlockFst T := rfl

theorem basePeriodMatrix_mul_one : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (1 : Mat ℂ (g + g)) = NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) :=
  Matrix.mul_one _

theorem basePeriodMatrix_mul_eq_periodBlockSnd_mul (T : Mat ℂ (g + g)) (hb : IsUnit (periodBlockSnd T).det) :
    NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T = periodBlockSnd T * NormalizedPeriodMatrix (per T) := by
  apply matrix_ext_column_blocks
  · show periodBlockFst T = _
    rw [submatrix_id_mul_columns, periodMatrix_submatrix_castAdd, period_eq_inv_periodBlockSnd_mul, mul_nonsing_inv_cancel_left _ _ hb]
  · show periodBlockSnd T = _
    rw [submatrix_id_mul_columns, periodMatrix_submatrix_natAdd, Matrix.mul_one]

theorem sim_of_period_eq {T T' : Mat ℂ (g + g)} (hb : IsUnit (periodBlockSnd T).det) (hb' : IsUnit (periodBlockSnd T').det)
    (h : per T = per T') : Sim T T' := by
  refine ⟨periodBlockSnd T * (periodBlockSnd T')⁻¹, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, det_mul]
    exact hb.mul (isUnit_nonsing_inv_det _ hb')
  · rw [basePeriodMatrix_mul_eq_periodBlockSnd_mul T hb, basePeriodMatrix_mul_eq_periodBlockSnd_mul T' hb', h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hb']

theorem period_transpose_of_isSp {T : Mat ℂ (g + g)} (hT : IsSymplecticMatrix T) (hb : IsUnit (periodBlockSnd T).det) :
    (per T)ᵀ = per T := by
  set b := periodBlockSnd T
  set Ω := per T
  have hT' : T * StandardAlternatingMatrix₂ ℂ g * Tᵀ = StandardAlternatingMatrix₂ ℂ g := by
    have := hT.transpose
    unfold IsSymplecticMatrix at this
    rwa [transpose_transpose] at this
  have h1 : (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T) * StandardAlternatingMatrix₂ ℂ g * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T)ᵀ = 0 := by
    have : (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T) * StandardAlternatingMatrix₂ ℂ g * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T)ᵀ =
        NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (T * StandardAlternatingMatrix₂ ℂ g * Tᵀ) * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)))ᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, hT', periodMatrix_mul_symplecticMatrix_mul_transpose]; simp
  have h2 : b * (Ω - Ωᵀ) * bᵀ = 0 := by
    rw [← h1, basePeriodMatrix_mul_eq_periodBlockSnd_mul T hb, ← periodMatrix_mul_symplecticMatrix_mul_transpose]
    simp only [transpose_mul, Matrix.mul_assoc]
    rfl
  have hbt : IsUnit bᵀ.det := by rwa [det_transpose]
  have h3 : Ω - Ωᵀ = 0 := by
    have : Ω - Ωᵀ = b⁻¹ * (b * (Ω - Ωᵀ) * bᵀ) * bᵀ⁻¹ := by
      rw [Matrix.mul_assoc b, nonsing_inv_mul_cancel_left _ _ hb,
        mul_nonsing_inv_cancel_right _ _ hbt]
    rw [this, h2]; simp
  exact (sub_eq_zero.mp h3).symm

theorem periodBlocks_eq_submatrix (T : Mat ℂ (g + g)) :
    periodBlockFst T = I • T.submatrix (Fin.castAdd g) (Fin.castAdd g) +
        T.submatrix (Fin.natAdd g) (Fin.castAdd g) ∧
      periodBlockSnd T = I • T.submatrix (Fin.castAdd g) (Fin.natAdd g) +
        T.submatrix (Fin.natAdd g) (Fin.natAdd g) := by
  constructor <;>
  · ext i j
    simp [-Fin.natAdd_eq_addNat, periodBlockFst, periodBlockSnd, NormalizedPeriodMatrix, mul_apply, Fin.sum_univ_add, Pi.single_apply, one_apply, ite_mul]

noncomputable def blockTriangularFrame (A D X : Mat ℝ g) : Mat ℝ (g + g) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 (D * X) D)

theorem isSp_blockTriangularFrame {A D X : Mat ℝ g} (h : Aᵀ * D = 1) (hX : Xᵀ = X) : IsSymplecticMatrix (blockTriangularFrame A D X) := by
  have h' : Dᵀ * A = 1 := by simpa using congrArg transpose h
  have e1 : Aᵀ * (D * X) = X := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  unfold IsSymplecticMatrix blockTriangularFrame StandardAlternatingMatrix₂
  rw [transpose_reindex, fromBlocks_transpose]
  simp only [reindex_apply, submatrix_mul_equiv]
  congr 1
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_mul, hX, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, Matrix.mul_assoc, h', e1, h, neg_zero,
    neg_add_cancel]

theorem blockTriangularFrame_sub_one (A D X : Mat ℝ g) :
    blockTriangularFrame A D X - 1 = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A - 1) 0 (D * X) (D - 1)) := by
  have : (1 : Mat ℝ (g + g)) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 1) := by
    rw [fromBlocks_one]; simp
  rw [this, blockTriangularFrame]
  ext i j
  simp only [Matrix.sub_apply, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with k | k <;> rcases y with l | l <;> simp

theorem periodBlocks_blockTriangularFrame (A D X : Mat ℝ g) :
    periodBlockFst (cx (blockTriangularFrame A D X)) = I • cx A + cx (D * X) ∧ periodBlockSnd (cx (blockTriangularFrame A D X)) = cx D := by
  obtain ⟨ha, hb⟩ := periodBlocks_eq_submatrix (cx (blockTriangularFrame A D X))
  refine ⟨ha.trans ?_, hb.trans ?_⟩
  · congr 2 <;> ext i j <;> simp [-Fin.natAdd_eq_addNat, cx, blockTriangularFrame]
  · have e1 : (cx (blockTriangularFrame A D X)).submatrix (Fin.castAdd g) (Fin.natAdd g) = 0 := by
      ext i j; simp [-Fin.natAdd_eq_addNat, cx, blockTriangularFrame]
    have e2 : (cx (blockTriangularFrame A D X)).submatrix (Fin.natAdd g) (Fin.natAdd g) = cx D := by
      ext i j; simp [-Fin.natAdd_eq_addNat, cx, blockTriangularFrame]
    rw [e1, e2, smul_zero, zero_add]

theorem period_blockTriangularFrame {A D X : Mat ℝ g} (h : Aᵀ * D = 1) :
    per (cx (blockTriangularFrame A D X)) = cx X + I • cx (Aᵀ * A) := by
  have hDA : D * Aᵀ = 1 := mul_eq_one_comm.mp h
  have hinv : (cx D)⁻¹ = cx Aᵀ := by
    apply inv_eq_left_inv
    rw [← complexify_mul₂, h, complexify_one]
  obtain ⟨ha, hb⟩ := periodBlocks_blockTriangularFrame A D X
  rw [period_eq_inv_periodBlockSnd_mul, ha, hb, hinv, Matrix.mul_add, Matrix.mul_smul, ← complexify_mul₂, ← complexify_mul₂,
    ← Matrix.mul_assoc, h, Matrix.one_mul, add_comm]

theorem isUnit_det_periodBlockSnd_blockTriangularFrame {A D X : Mat ℝ g} (h : Aᵀ * D = 1) : IsUnit (periodBlockSnd (cx (blockTriangularFrame A D X))).det := by
  rw [(periodBlocks_blockTriangularFrame A D X).2]
  have : cx D * cx Aᵀ = 1 := by rw [← complexify_mul₂, mul_eq_one_comm.mp h, complexify_one]
  exact IsUnit.of_mul_eq_one (cx Aᵀ).det (by rw [← det_mul, this, det_one])

end MumfordTateTateForms
