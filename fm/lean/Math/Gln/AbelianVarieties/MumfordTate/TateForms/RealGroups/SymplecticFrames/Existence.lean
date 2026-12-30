import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.NormLowerBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem Sieg.exists_frame {Ω : Mat ℂ g} (h : Sieg Ω) :
    ∃ s : Mat ℝ (g + g), IsSymplecticMatrix s ∧ per (cx s) = Ω := by
  obtain ⟨A, D, -, -, hs, hp⟩ := exists_blockTriangularFrame_period_eq h
  exact ⟨_, hs, hp⟩

theorem per_bound (g : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : Mat ℝ (g + g), IsSymplecticMatrix s →
    nm (per (cx s)) ≤ C * nm s ^ 4 ∧ Reg (C * nm s ^ 2) (per (cx s)) := by
  have hG : 0 ≤ (g : ℝ) * g := mul_self_nonneg _
  refine ⟨2 * ((g : ℝ) * g) + 1, by linarith, fun s hs => ?_⟩
  obtain ⟨A, D, hD, hA, hX, hsq⟩ := exists_blocks_entrySquareSum_eq_of_isSp hs
  have hq : entrySquareSum s ≤ nm s ^ 2 := entrySquareSum_le_entryNorm_sq s
  have hns := entryNorm_nonneg s
  have qA := entrySquareSum_nonneg A
  have qC := entrySquareSum_nonneg (D * (per (cx s)).map re)
  have qD := entrySquareSum_nonneg D
  constructor
  · have hA2 : nm A ^ 2 ≤ ((g : ℝ) * g) * entrySquareSum A := by
      have := entryNorm_sq_le_card_mul_entrySquareSum A; rwa [Fintype.card_fin] at this
    have hC2 : nm (D * (per (cx s)).map re) ^ 2 ≤
        ((g : ℝ) * g) * entrySquareSum (D * (per (cx s)).map re) := by
      have := entryNorm_sq_le_card_mul_entrySquareSum (D * (per (cx s)).map re); rwa [Fintype.card_fin] at this
    have hYn : nm ((per (cx s)).map im) ≤ nm A ^ 2 := by
      rw [← hA]
      calc nm (Aᵀ * A) ≤ nm Aᵀ * nm A := matrixNorm_mul_le₄ _ _
        _ = nm A ^ 2 := by rw [matrixNorm_transpose, sq]
    have hXn : nm ((per (cx s)).map re) ≤ nm A * nm (D * (per (cx s)).map re) := by
      conv_lhs => rw [hX]
      calc nm (Aᵀ * (D * (per (cx s)).map re)) ≤ nm Aᵀ * nm (D * (per (cx s)).map re) :=
            matrixNorm_mul_le₄ _ _
        _ = _ := by rw [matrixNorm_transpose]
    have hΩ : nm (per (cx s)) ≤ nm ((per (cx s)).map re) + nm ((per (cx s)).map im) := by
      conv_lhs => rw [matrix_eq_re_add_I_smul_im (per (cx s))]
      exact entryNorm_complexify_add_I_smul_le _ _
    have hsum : entrySquareSum A + entrySquareSum (D * (per (cx s)).map re) ≤ nm s ^ 2 := by linarith
    have key : nm (per (cx s)) ≤ 2 * ((g : ℝ) * g) * nm s ^ 2 := by
      have h4 := mul_le_mul_of_nonneg_left hsum hG
      have s1 : nm (per (cx s)) ≤ nm A * nm (D * (per (cx s)).map re) + nm A ^ 2 := by linarith
      have s2 : nm A * nm (D * (per (cx s)).map re) ≤
          (nm A ^ 2 + nm (D * (per (cx s)).map re) ^ 2) / 2 := by
        nlinarith [sq_nonneg (nm A - nm (D * (per (cx s)).map re))]
      have s3 : nm A ^ 2 + nm (D * (per (cx s)).map re) ^ 2 ≤
          ((g : ℝ) * g) * (entrySquareSum A + entrySquareSum (D * (per (cx s)).map re)) := by
        rw [mul_add]; linarith
      have s5 := sq_nonneg (nm (D * (per (cx s)).map re))
      have s6 := mul_nonneg hG (sq_nonneg (nm s))
      linarith
    rcases Nat.eq_zero_or_pos g with hg | hg
    · have h0 : (g : ℝ) * g = 0 := by simp [hg]
      rw [h0] at key ⊢
      nlinarith [pow_nonneg hns 4]
    · have h1 := one_le_entryNorm_of_isSp hs hg
      have h6 : 1 ≤ nm s ^ 2 := by nlinarith
      have h5 : nm s ^ 2 ≤ nm s ^ 4 := by
        nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (nm s))]
      nlinarith [mul_le_mul_of_nonneg_left h5 hG, pow_nonneg hns 4]
  · intro v
    have hDA : Dᵀ * A = 1 := by simpa using congrArg transpose hD
    have hY : v ⬝ᵥ ((per (cx s)).map im *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [← hA, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hv : Dᵀ *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, hDA, one_mulVec]
    have huu : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hqD : entrySquareSum D ≤ nm s ^ 2 := by linarith
    rw [hY]
    have hext := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ((g : ℝ) * g))
      (sq_nonneg (nm s))) huu
    calc v ⬝ᵥ v = (Dᵀ *ᵥ (A *ᵥ v)) ⬝ᵥ (Dᵀ *ᵥ (A *ᵥ v)) := by rw [hv]
      _ ≤ entrySquareSum D * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := cauchySchwarz_transpose_mulVec_le_entrySquareSum D _
      _ ≤ nm s ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := mul_le_mul_of_nonneg_right hqD huu
      _ ≤ (2 * ((g : ℝ) * g) + 1) * nm s ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by nlinarith

theorem entryNorm_periodBlocks_sub_le (T : Mat ℂ (g + g)) :
    nm (periodBlockFst T - I • 1) ≤ 2 * g * nm (T - 1) ∧ nm (periodBlockSnd T - 1) ≤ 2 * g * nm (T - 1) := by
  have hP : nm (NormalizedPeriodMatrix (I • (1 : Mat ℂ g))) ≤ 2 * g := by
    rw [entryNorm_eq_add_column_blocks, periodMatrix_submatrix_castAdd, periodMatrix_submatrix_natAdd, entryNorm_one]
    have := entryNorm_I_smul_le (1 : Mat ℂ g)
    rw [entryNorm_one] at this
    linarith
  have hM : nm (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (T - 1)) ≤ 2 * g * nm (T - 1) :=
    (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right hP (entryNorm_nonneg _))
  have e1 : (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (T - 1)).submatrix id (Fin.castAdd g) = periodBlockFst T - I • 1 := by
    ext i j
    have := congrArg (fun M => M i j) (periodMatrix_submatrix_castAdd (I • (1 : Mat ℂ g)))
    simp only [submatrix_apply, id] at this
    simp only [periodBlockFst, Matrix.mul_sub, Matrix.mul_one, submatrix_apply, id, Matrix.sub_apply, this]
  have e2 : (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (T - 1)).submatrix id (Fin.natAdd g) = periodBlockSnd T - 1 := by
    ext i j
    have := congrArg (fun M => M i j) (periodMatrix_submatrix_natAdd (I • (1 : Mat ℂ g)))
    simp only [submatrix_apply, id] at this
    simp only [periodBlockSnd, Matrix.mul_sub, Matrix.mul_one, submatrix_apply, id, Matrix.sub_apply, this]
  have hc := entryNorm_eq_add_column_blocks (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (T - 1))
  rw [e1, e2] at hc
  have h1 := entryNorm_nonneg (periodBlockFst T - I • 1)
  have h2 := entryNorm_nonneg (periodBlockSnd T - 1)
  constructor <;> linarith

theorem exists_near (g : ℕ) : ∃ (r₀ C : ℝ), 0 < r₀ ∧ 1 ≤ C ∧ ∀ T : Mat ℂ (g + g), IsSymplecticMatrix T →
    nm (T - 1) ≤ r₀ → ∃ s : Mat ℝ (g + g), IsSymplecticMatrix s ∧ Sim T (cx s) ∧ nm (s - 1) ≤ C * nm (T - 1) := by
  have hG : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hK0 : (0 : ℝ) ≤ 4 * g * (g + 1) := by positivity
  have hC0 : (0 : ℝ) ≤ (4 * g + 2) * (4 * g * (g + 1)) := by positivity
  refine ⟨1 / (8 * ((g : ℝ) + 1) ^ 3), (4 * g + 2) * (4 * g * (g + 1)) + 1, by positivity,
    by linarith, fun T hT hTn => ?_⟩
  have hε0 : 0 ≤ nm (T - 1) := entryNorm_nonneg _
  have hr : nm (T - 1) * (8 * ((g : ℝ) + 1) ^ 3) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hTn
  have hG1 : (g : ℝ) + 1 ≤ ((g : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hG2 : ((g : ℝ) + 1) ^ 2 ≤ ((g : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hε1 : ((g : ℝ) + 1) * nm (T - 1) ≤ 1 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right hG1 hε0]
  have hε2 : ((g : ℝ) + 1) ^ 2 * nm (T - 1) ≤ 1 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right hG2 hε0]
  have hε3 : ((g : ℝ) + 1) ^ 3 * nm (T - 1) ≤ 1 / 8 := by nlinarith
  obtain ⟨ha, hb⟩ := entryNorm_periodBlocks_sub_le T
  have hb1 : nm (periodBlockSnd T - 1) ≤ 1 / 4 := by nlinarith
  obtain ⟨hbu, hbi⟩ := matrixNorm_inv_sub_one_le (hb1.trans (by norm_num))
  have hbdet : IsUnit (periodBlockSnd T).det := (isUnit_iff_isUnit_det _).mp hbu
  have hbn : nm (periodBlockSnd T)⁻¹ ≤ 1 + g := by
    have := entryNorm_le_sub_one_add (periodBlockSnd T)⁻¹; linarith
  have hper : nm (per T - I • 1) ≤ 4 * g * (g + 1) * nm (T - 1) := by
    have e : per T - I • 1 = (periodBlockSnd T)⁻¹ * ((periodBlockFst T - I • 1) - I • (periodBlockSnd T - 1)) := by
      rw [period_eq_inv_periodBlockSnd_mul]
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, nonsing_inv_mul _ hbdet, smul_sub]
      abel
    rw [e]
    have h1 := matrixNorm_mul_le₄ (periodBlockSnd T)⁻¹ ((periodBlockFst T - I • 1) - I • (periodBlockSnd T - 1))
    have h2 := matrixNorm_sub_le (periodBlockFst T - I • 1) (I • (periodBlockSnd T - 1))
    have h3 := entryNorm_I_smul_le (periodBlockSnd T - 1)
    have h4 := entryNorm_nonneg ((periodBlockFst T - I • 1) - I • (periodBlockSnd T - 1))
    have h5 : nm ((periodBlockFst T - I • 1) - I • (periodBlockSnd T - 1)) ≤ 4 * g * nm (T - 1) := by linarith
    calc _ ≤ nm (periodBlockSnd T)⁻¹ * nm ((periodBlockFst T - I • 1) - I • (periodBlockSnd T - 1)) := h1
      _ ≤ (1 + g) * (4 * g * nm (T - 1)) := mul_le_mul hbn h5 h4 (by positivity)
      _ = 4 * g * (g + 1) * nm (T - 1) := by ring
  have hKε : 4 * (g : ℝ) * (g + 1) * nm (T - 1) ≤ 1 / 2 := by nlinarith
  have hGKε : (g : ℝ) * (4 * g * (g + 1) * nm (T - 1)) ≤ 1 / 2 := by nlinarith
  have hKε0 : 0 ≤ 4 * (g : ℝ) * (g + 1) * nm (T - 1) := mul_nonneg hK0 hε0
  have hsym := period_transpose_of_isSp hT hbdet
  have hXs : ((per T).map re)ᵀ = (per T).map re := by rw [← transpose_map, hsym]
  have hYs : ((per T).map im)ᵀ = (per T).map im := by rw [← transpose_map, hsym]
  have hY1 : nm ((per T).map im - 1) ≤ 4 * g * (g + 1) * nm (T - 1) :=
    (entryNorm_im_sub_one_le _).trans hper
  have hXn : nm ((per T).map re) ≤ 4 * g * (g + 1) * nm (T - 1) := (entryNorm_re_le _).trans hper
  have hpd : ((per T).map im).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · show ((per T).map im)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, hYs]
    · have hxx : 0 < x ⬝ᵥ x := by
        have h0 : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
        have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        exact lt_of_le_of_ne h1 (Ne.symm h0)
      have e : x ⬝ᵥ ((per T).map im *ᵥ x) = x ⬝ᵥ x + x ⬝ᵥ (((per T).map im - 1) *ᵥ x) := by
        rw [sub_mulVec, one_mulVec, dotProduct_sub]; ring
      have hq := (abs_le.mp (abs_dotProduct_mulVec_le_entryNorm_mul ((per T).map im - 1) x)).1
      have hm := mul_le_mul_of_nonneg_right (hY1.trans hKε) hxx.le
      rw [star_trivial, e]
      nlinarith
  obtain ⟨A, hAA, hAs⟩ := exists_transpose_mul_eq_entrySquareSum_sub_one_le _ hpd.posSemidef
  have hA1 : nm (A - 1) ≤ (g : ℝ) * (4 * g * (g + 1) * nm (T - 1)) := by
    have h1 := entryNorm_sq_le_card_mul_entrySquareSum (A - 1)
    rw [Fintype.card_fin] at h1
    have h2 := entrySquareSum_le_entryNorm_sq ((per T).map im - 1)
    have hgg : (0 : ℝ) ≤ g * g := mul_nonneg hG hG
    have h3 : nm (A - 1) ^ 2 ≤ ((g : ℝ) * (4 * g * (g + 1) * nm (T - 1))) ^ 2 := by
      calc nm (A - 1) ^ 2 ≤ (g : ℝ) * g * entrySquareSum (A - 1) := h1
        _ ≤ (g : ℝ) * g * entrySquareSum ((per T).map im - 1) := mul_le_mul_of_nonneg_left hAs hgg
        _ ≤ (g : ℝ) * g * nm ((per T).map im - 1) ^ 2 := mul_le_mul_of_nonneg_left h2 hgg
        _ ≤ (g : ℝ) * g * (4 * g * (g + 1) * nm (T - 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (entryNorm_nonneg _) hY1 2) hgg
        _ = ((g : ℝ) * (4 * g * (g + 1) * nm (T - 1))) ^ 2 := by ring
    have h4 := entryNorm_nonneg (A - 1)
    nlinarith [mul_nonneg hG hKε0]
  have hAt : Aᵀ - 1 = (A - 1)ᵀ := by rw [transpose_sub, transpose_one]
  have hAt1 : nm (Aᵀ - 1) ≤ 1 / 2 := by rw [hAt, matrixNorm_transpose]; linarith
  obtain ⟨hAtu, hAti⟩ := matrixNorm_inv_sub_one_le hAt1
  rw [hAt, matrixNorm_transpose] at hAti
  have hD : Aᵀ * (Aᵀ)⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hAtu)
  refine ⟨blockTriangularFrame A (Aᵀ)⁻¹ ((per T).map re), isSp_blockTriangularFrame hD hXs, ?_, ?_⟩
  · apply sim_of_period_eq hbdet (isUnit_det_periodBlockSnd_blockTriangularFrame hD)
    rw [period_blockTriangularFrame hD, hAA]
    exact matrix_eq_re_add_I_smul_im (per T)
  · rw [blockTriangularFrame_sub_one, entryNorm_reindex, entryNorm_fromBlocks, entryNorm_zero_matrix, add_zero]
    have hDn : nm (Aᵀ)⁻¹ ≤ 1 + g := by
      have := entryNorm_le_sub_one_add (Aᵀ)⁻¹; linarith
    have hDX : nm ((Aᵀ)⁻¹ * (per T).map re) ≤ (1 + g) * (4 * g * (g + 1) * nm (T - 1)) :=
      (matrixNorm_mul_le₄ _ _).trans (mul_le_mul hDn hXn (entryNorm_nonneg _) (by positivity))
    nlinarith

theorem exists_entryNorm_le_of_period_near (g : ℕ) : ∃ C : ℝ, ∀ s : Mat ℝ (g + g), IsSymplecticMatrix s →
    nm (per (cx s) - I • 1) ≤ 1 / 2 → nm s ≤ C := by
  refine ⟨1 + (((g : ℝ) + g) * ((g : ℝ) + g)) * (3 * (g : ℝ) + 3), fun s hs hn => ?_⟩
  obtain ⟨A, D, hD, hA, -, hsq⟩ := exists_blocks_entrySquareSum_eq_of_isSp hs
  have hG : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hY1 : nm ((per (cx s)).map im - 1) ≤ 1 / 2 := (entryNorm_im_sub_one_le _).trans hn
  have hXn : nm ((per (cx s)).map re) ≤ 1 / 2 := (entryNorm_re_le _).trans hn
  have hYn : nm ((per (cx s)).map im) ≤ 1 / 2 + g := by
    have := entryNorm_le_sub_one_add ((per (cx s)).map im); linarith
  obtain ⟨-, hinv⟩ := matrixNorm_inv_sub_one_le hY1
  have hYi : nm ((per (cx s)).map im)⁻¹ ≤ 1 + g := by
    have := entryNorm_le_sub_one_add ((per (cx s)).map im)⁻¹; linarith
  have hDA : D * Aᵀ = 1 := mul_eq_one_comm.mp hD
  have hADt : A * Dᵀ = 1 := by simpa using congrArg transpose hDA
  have hDD : Dᵀ * D = ((per (cx s)).map im)⁻¹ := by
    refine (inv_eq_right_inv ?_).symm
    rw [← hA, Matrix.mul_assoc, ← Matrix.mul_assoc A, hADt, Matrix.one_mul, hD]
  have qA : entrySquareSum A ≤ 1 / 2 + g := by
    rw [entrySquareSum_eq_trace, hA]; exact (trace_le_entryNorm _).trans hYn
  have qD : entrySquareSum D ≤ 1 + g := by
    rw [entrySquareSum_eq_trace, hDD]; exact (trace_le_entryNorm _).trans hYi
  have qC : entrySquareSum (D * (per (cx s)).map re) ≤ (1 + g) / 4 := by
    rw [entrySquareSum_eq_trace]
    have e : (D * (per (cx s)).map re)ᵀ * (D * (per (cx s)).map re) =
        ((per (cx s)).map re)ᵀ * ((per (cx s)).map im)⁻¹ * (per (cx s)).map re := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ, hDD, Matrix.mul_assoc]
    rw [e]
    refine (trace_le_entryNorm _).trans ?_
    have a1 := mul_le_mul ((le_of_eq (matrixNorm_transpose ((per (cx s)).map re))).trans hXn) hYi (entryNorm_nonneg _) (by norm_num)
    calc nm (((per (cx s)).map re)ᵀ * ((per (cx s)).map im)⁻¹ * (per (cx s)).map re)
        ≤ nm (((per (cx s)).map re)ᵀ * ((per (cx s)).map im)⁻¹) * nm ((per (cx s)).map re) :=
          matrixNorm_mul_le₄ _ _
      _ ≤ nm ((per (cx s)).map re)ᵀ * nm ((per (cx s)).map im)⁻¹ * nm ((per (cx s)).map re) :=
          mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (entryNorm_nonneg _)
      _ ≤ 1 / 2 * (1 + g) * (1 / 2) := mul_le_mul a1 hXn (entryNorm_nonneg _) (by positivity)
      _ = (1 + g) / 4 := by ring
  have hq : entrySquareSum s ≤ 3 * g + 3 := by rw [hsq]; linarith
  have hs2 : nm s ^ 2 ≤ (((g : ℝ) + g) * ((g : ℝ) + g)) * entrySquareSum s := by
    have := entryNorm_sq_le_card_mul_entrySquareSum s; rwa [Fintype.card_fin, Nat.cast_add] at this
  have hGG : 0 ≤ ((g : ℝ) + g) * ((g : ℝ) + g) := mul_self_nonneg _
  have := mul_le_mul_of_nonneg_left hq hGG
  nlinarith [sq_nonneg (nm s - 1)]

end MumfordTateTateForms
