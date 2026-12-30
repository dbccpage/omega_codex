import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis

open Matrix Polynomial

namespace MumfordTateTateForms

variable {g : ℕ}

noncomputable def complexMatrixRealForm (M : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
  fromBlocks (M.map Complex.re) (M.map Complex.im) (-(M.map Complex.im)) (M.map Complex.re)

theorem complexMatrixRealForm_mul (M N : Matrix (Fin g) (Fin g) ℂ) :
    complexMatrixRealForm (M * N) = complexMatrixRealForm M * complexMatrixRealForm N := by
  ext (i | i) (j | j) <;>
  simp [complexMatrixRealForm, Matrix.mul_apply, Fintype.sum_sum_type, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_eq_add_neg,
    Finset.sum_neg_distrib, mul_neg, neg_mul] <;> ring

theorem complexMatrixRealForm_one : complexMatrixRealForm (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [complexMatrixRealForm, Matrix.one_apply, h]

theorem complexMatrixRealForm_star (M : Matrix (Fin g) (Fin g) ℂ) : complexMatrixRealForm (star M) = (complexMatrixRealForm M)ᵀ := by
  ext (i | i) (j | j) <;> simp [complexMatrixRealForm, Matrix.star_apply, Complex.star_def]

theorem complexMatrixRealForm_neg (M : Matrix (Fin g) (Fin g) ℂ) : complexMatrixRealForm (-M) = -complexMatrixRealForm M := by
  ext (i | i) (j | j) <;> simp [complexMatrixRealForm]

theorem complexMatrixRealForm_I_smul_one : complexMatrixRealForm (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) = fromBlocks 0 1 (-1) 0 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [complexMatrixRealForm, Matrix.one_apply, h]

theorem complexMatrixRealForm_inj {M N : Matrix (Fin g) (Fin g) ℂ} (h : complexMatrixRealForm M = complexMatrixRealForm N) : M = N := by
  ext i j
  have h1 := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  have h2 := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
  simp only [complexMatrixRealForm, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.map_apply] at h1 h2
  exact Complex.ext h1 h2

theorem exists_complexMatrixRealForm_eq_of_commute {y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hE : y * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * y) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, complexMatrixRealForm H = y := by
  refine ⟨Matrix.of fun i j => ⟨y (Sum.inl i) (Sum.inl j), y (Sum.inl i) (Sum.inr j)⟩, ?_⟩
  ext (i | i) (j | j)
  · simp [complexMatrixRealForm]
  · simp [complexMatrixRealForm]
  · have h := congrFun (congrFun hE (Sum.inl i)) (Sum.inl j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h
    simp [complexMatrixRealForm]
    linarith
  · have h := congrFun (congrFun hE (Sum.inl i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h
    simp [complexMatrixRealForm]
    linarith

noncomputable def imaginaryRangeDiagonal (g : ℕ) : Matrix (Fin g) (Fin g) ℂ :=
  diagonal fun j : Fin g => Complex.I * (((j : ℕ) : ℂ) + 1)

theorem star_imaginaryRangeDiagonal : star (imaginaryRangeDiagonal g) = -imaginaryRangeDiagonal g := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [imaginaryRangeDiagonal, Matrix.star_apply, Complex.ext_iff]
  · simp [imaginaryRangeDiagonal, Matrix.star_apply, Matrix.diagonal_apply, h, Ne.symm h]

theorem separable_charpoly_imaginaryRangeDiagonal : (complexMatrixRealForm (imaginaryRangeDiagonal g)).charpoly.Separable := by
  classical
  let T : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
    fromBlocks 1 1 (Complex.I • 1) (-(Complex.I • 1))
  let T2 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
    (1 / 2 : ℂ) • fromBlocks 1 (-(Complex.I • 1)) 1 (Complex.I • 1)
  let d : Fin g ⊕ Fin g → ℂ := Sum.elim (fun j => Complex.I * (((j : ℕ) : ℂ) + 1))
    (fun j => -(Complex.I * (((j : ℕ) : ℂ) + 1)))
  let Z := (complexMatrixRealForm (imaginaryRangeDiagonal g)).map Complex.ofRealHom
  have hZT : Z * T = T * diagonal d := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;>
      simp [Z, T, d, complexMatrixRealForm, imaginaryRangeDiagonal, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.diagonal_apply, h, Complex.ext_iff] <;> ring
  have hTT : T * T2 = 1 := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;>
      simp [T, T2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h, Complex.ext_iff] <;>
      norm_num
  have hT2T : T2 * T = 1 := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;>
      simp [T, T2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h, Complex.ext_iff] <;>
      norm_num
  have hZ : Z = T * diagonal d * T2 := by
    rw [← hZT, mul_assoc, hTT, mul_one]
  have hd : Function.Injective d := by
    rintro (a | a) (b | b) h
    · have h1 := congrArg Complex.im h
      simp [d] at h1
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast h1))
    · exfalso
      have h1 := congrArg Complex.im h
      simp [d] at h1
      have ha : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · exfalso
      have h1 := congrArg Complex.im h
      simp [d] at h1
      have ha : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have h1 := congrArg Complex.im h
      simp [d] at h1
      exact congrArg Sum.inr (Fin.ext (by exact_mod_cast h1))
  have hc : Z.charpoly = ∏ s, (X - C (d s)) := by
    rw [hZ, Matrix.charpoly_mul_comm, ← mul_assoc, hT2T, one_mul, charpoly_diagonal]
  rw [← separable_map Complex.ofRealHom, ← Matrix.charpoly_map]
  change Z.charpoly.Separable
  rw [hc]
  exact separable_prod_X_sub_C_iff.2 hd

theorem exists_skew_separable_commuting_blocks {y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} (hs : yᵀ = -y)
    (hE : y * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * y) :
    ∃ W : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ, Wᵀ = -W ∧
      W * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * W ∧ W * y = y * W ∧
      W.charpoly.Separable := by
  obtain ⟨H, rfl⟩ := exists_complexMatrixRealForm_eq_of_commute hE
  have hH : star H = -H := complexMatrixRealForm_inj (by rw [complexMatrixRealForm_star, hs, complexMatrixRealForm_neg])
  set K : Matrix (Fin g) (Fin g) ℂ := Complex.I • H with hKdef
  have hK : K.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hKdef, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, hH, Complex.star_def,
      Complex.conj_I, smul_neg, neg_smul, neg_neg]
  have hspec := hK.spectral_theorem
  set U := hK.eigenvectorUnitary
  set M := Unitary.conjStarAlgAut ℂ (Matrix (Fin g) (Fin g) ℂ) U (imaginaryRangeDiagonal g) with hMdef
  have hMK : M * K = K * M := by
    rw [hspec, hMdef, ← map_mul, ← map_mul, imaginaryRangeDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext j
    exact mul_comm _ _
  have hHK : H = (-Complex.I) • K := by
    rw [hKdef, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hMH : M * H = H * M := by
    rw [hHK, Matrix.mul_smul, Matrix.smul_mul, hMK]
  have hMs : star M = -M := by
    rw [hMdef, ← map_star, star_imaginaryRangeDiagonal, map_neg]
  have hUU : star (U : Matrix (Fin g) (Fin g) ℂ) * U = 1 := Unitary.star_mul_self_of_mem U.2
  refine ⟨complexMatrixRealForm M, ?_, ?_, ?_, ?_⟩
  · rw [← complexMatrixRealForm_star, hMs, complexMatrixRealForm_neg]
  · rw [← complexMatrixRealForm_I_smul_one, ← complexMatrixRealForm_mul, ← complexMatrixRealForm_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      one_mul]
  · rw [← complexMatrixRealForm_mul, ← complexMatrixRealForm_mul, hMH]
  · have hM : M = (U : Matrix (Fin g) (Fin g) ℂ) * imaginaryRangeDiagonal g * star (U : Matrix (Fin g) (Fin g) ℂ) := rfl
    rw [hM, complexMatrixRealForm_mul, complexMatrixRealForm_mul, Matrix.charpoly_mul_comm, ← mul_assoc, ← complexMatrixRealForm_mul, hUU,
      complexMatrixRealForm_one, one_mul]
    exact separable_charpoly_imaginaryRangeDiagonal

theorem exists_skew_separable_commuting {y : Mat ℝ (g + g)} (hs : yᵀ = -y) (hE : y * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * y) :
    ∃ W : Mat ℝ (g + g), Wᵀ = -W ∧ W * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * W ∧ W * y = y * W ∧
      W.charpoly.Separable := by
  let e : Fin g ⊕ Fin g ≃ Fin (g + g) := finSumFinEquiv
  let A := reindexAlgEquiv ℝ ℝ e.symm
  let B := reindexAlgEquiv ℝ ℝ e
  have hBA : ∀ Y : Mat ℝ (g + g), B (A Y) = Y := fun Y => by
    ext i j; simp [A, B, reindexAlgEquiv_apply]
  have hBE : B (fromBlocks 0 1 (-1) 0) = StandardAlternatingMatrix₂ ℝ g := rfl
  have hAE : A (StandardAlternatingMatrix₂ ℝ g) = fromBlocks 0 1 (-1) 0 := by
    rw [← hBE]; ext i j; simp [A, B, reindexAlgEquiv_apply]
  have hs' : (A y)ᵀ = -(A y) := by
    ext i j
    have := congrFun (congrFun hs (e i)) (e j)
    simpa [A, reindexAlgEquiv_apply] using this
  have hE' : A y * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * A y := by
    rw [← hAE, ← map_mul, ← map_mul, hE]
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_skew_separable_commuting_blocks hs' hE'
  refine ⟨B W, ?_, ?_, ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun h1 (e.symm i)) (e.symm j)
    simpa [B, reindexAlgEquiv_apply] using this
  · rw [← hBE, ← map_mul, ← map_mul, h2]
  · rw [← hBA y, ← map_mul, ← map_mul, h3]
  · have : (B W).charpoly = W.charpoly := by
      simp only [B, reindexAlgEquiv_apply, charpoly_reindex]
    rw [this]; exact h4

end MumfordTateTateForms
