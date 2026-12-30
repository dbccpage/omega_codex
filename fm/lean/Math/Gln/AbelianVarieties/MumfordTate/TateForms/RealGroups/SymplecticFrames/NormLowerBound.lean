import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.PeriodBlocks

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem entrySquareSum_zero {a b : Type} [Fintype a] [Fintype b] : entrySquareSum (0 : Matrix a b ℝ) = 0 := by
  simp [entrySquareSum]

theorem entryNorm_zero_matrix {S a b : Type} [Fintype a] [Fintype b] [SeminormedAddCommGroup S] :
    nm (0 : Matrix a b S) = 0 := by
  simp [nm]

theorem entryNorm_le_sub_one_add {S : Type} [NormedCommRing S] [NormOneClass S] (M : Mat S n) :
    nm M ≤ nm (M - 1) + n := by
  have := nm_add (M - 1) 1
  rw [sub_add_cancel, entryNorm_one] at this
  exact this

theorem entryNorm_eq_add_column_blocks {S a : Type} [Fintype a] [Norm S] (M : Matrix a (Fin (g + g)) S) :
    nm M = nm (M.submatrix id (Fin.castAdd g)) + nm (M.submatrix id (Fin.natAdd g)) := by
  unfold nm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_add _

theorem entryNorm_complexify_add_I_smul_le (X Y : Mat ℝ g) : nm (cx X + I • cx Y) ≤ nm X + nm Y := by
  unfold nm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, cx, map_apply, smul_eq_mul]
  calc ‖(X i j : ℂ) + I * (Y i j : ℂ)‖ ≤ ‖(X i j : ℂ)‖ + ‖I * (Y i j : ℂ)‖ := norm_add_le _ _
    _ = ‖X i j‖ + ‖Y i j‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]

theorem entryNorm_re_le (Ω : Mat ℂ g) : nm (Ω.map re) ≤ nm (Ω - I • 1) := by
  unfold nm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have e : (Ω.map re) i j = ((Ω - I • 1) i j).re := by
    by_cases h : i = j <;> simp [h, one_apply]
  rw [e, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem entryNorm_im_sub_one_le (Ω : Mat ℂ g) : nm (Ω.map im - 1) ≤ nm (Ω - I • 1) := by
  unfold nm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have e : (Ω.map im - 1) i j = ((Ω - I • 1) i j).im := by
    by_cases h : i = j <;> simp [h, one_apply]
  rw [e, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

theorem entryNorm_I_smul_le (M : Mat ℂ g) : nm (I • M) ≤ nm M := by
  have := nm_smul I M
  rwa [Complex.norm_I, one_mul] at this

theorem exists_blockTriangularFrame_period_eq {Ω : Mat ℂ g} (h : Sieg Ω) : ∃ A D : Mat ℝ g, Aᵀ * D = 1 ∧
    Aᵀ * A = Ω.map im ∧ IsSymplecticMatrix (blockTriangularFrame A D (Ω.map re)) ∧ per (cx (blockTriangularFrame A D (Ω.map re))) = Ω := by
  obtain ⟨hsym, hpd⟩ := h
  obtain ⟨A, hA, -⟩ := exists_transpose_mul_eq_entrySquareSum_sub_one_le _ hpd.posSemidef
  have hdet : IsUnit Aᵀ.det := by
    have hpos := hpd.det_pos
    rw [← hA, det_mul] at hpos
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hD : Aᵀ * (Aᵀ)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hX : (Ω.map re)ᵀ = Ω.map re := by rw [← transpose_map, hsym.eq]
  refine ⟨A, (Aᵀ)⁻¹, hD, hA, isSp_blockTriangularFrame hD hX, ?_⟩
  rw [period_blockTriangularFrame hD, hA]
  exact (matrix_eq_re_add_I_smul_im Ω).symm

theorem exists_blocks_entrySquareSum_eq_of_isSp {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) : ∃ A D : Mat ℝ g, Aᵀ * D = 1 ∧
    Aᵀ * A = (per (cx s)).map im ∧
    (per (cx s)).map re = Aᵀ * (D * (per (cx s)).map re) ∧
    entrySquareSum s = entrySquareSum A + entrySquareSum (D * (per (cx s)).map re) + entrySquareSum D := by
  have hU : InU (cx s) := ⟨s, hs, Sim.refl _⟩
  obtain ⟨A, D, hD, hA, hs', hp⟩ := exists_blockTriangularFrame_period_eq hU.sieg
  have hU' : InU (cx (blockTriangularFrame A D ((per (cx s)).map re))) := ⟨_, hs', Sim.refl _⟩
  have hsim := sim_of_per_eq hU hU' hp.symm
  have hgram := (sim_complexify_iff_transpose_mul_eq hs hs').1 hsim
  refine ⟨A, D, hD, hA, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
  · rw [entrySquareSum_eq_sum_diag, hgram, ← entrySquareSum_eq_sum_diag, blockTriangularFrame, entrySquareSum_reindex, entrySquareSum_fromBlocks, entrySquareSum_zero, add_zero]

theorem one_le_entryNorm_of_isSp {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) (hg : 0 < g) : 1 ≤ nm s := by
  have hE : 1 ≤ nm (StandardAlternatingMatrix₂ ℝ g) := by
    have := norm_entry_le_entryNorm (StandardAlternatingMatrix₂ ℝ g) (Fin.castAdd g ⟨0, hg⟩) (Fin.natAdd g ⟨0, hg⟩)
    simp only [StandardAlternatingMatrix₂, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, one_apply_eq, norm_one] at this
    exact this
  have hs' : sᵀ * StandardAlternatingMatrix₂ ℝ g * s = StandardAlternatingMatrix₂ ℝ g := hs
  have h1 : nm (StandardAlternatingMatrix₂ ℝ g) ≤ nm s ^ 2 * nm (StandardAlternatingMatrix₂ ℝ g) := by
    calc nm (StandardAlternatingMatrix₂ ℝ g) = nm (sᵀ * StandardAlternatingMatrix₂ ℝ g * s) := by rw [hs']
      _ ≤ nm (sᵀ * StandardAlternatingMatrix₂ ℝ g) * nm s := matrixNorm_mul_le₄ _ _
      _ ≤ nm sᵀ * nm (StandardAlternatingMatrix₂ ℝ g) * nm s :=
          mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (entryNorm_nonneg s)
      _ = nm s ^ 2 * nm (StandardAlternatingMatrix₂ ℝ g) := by rw [matrixNorm_transpose]; ring
  have h2 : 1 ≤ nm s ^ 2 := by
    by_contra hc
    push_neg at hc
    nlinarith
  nlinarith [entryNorm_nonneg s]

end MumfordTateTateForms
