import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.Logarithm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

theorem basePeriodMatrix_mul_apply (Y : Mat ℂ (g + g)) (i : Fin g) (j : Fin (g + g)) :
    (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * Y) i j = I * Y (Fin.castAdd g i) j + Y (Fin.natAdd g i) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [NormalizedPeriodMatrix, Matrix.of_apply, Fin.append_left, Fin.append_right]
  simp [Matrix.one_apply, Pi.single_apply]

theorem eq_zero_of_basePeriodMatrix_mul_complexify {Y : Mat ℝ (g + g)} (h : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx Y = 0) :
    Y = 0 := by
  have key : ∀ (i : Fin g) j, Y (Fin.castAdd g i) j = 0 ∧ Y (Fin.natAdd g i) j = 0 := by
    intro i j
    have h0 := congrFun (congrFun h i) j
    rw [basePeriodMatrix_mul_apply] at h0
    simp only [cx, Matrix.map_apply, Matrix.zero_apply] at h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    exact ⟨by simpa using h2, by simpa using h1⟩
  ext k j
  induction k using Fin.addCases with
  | left i => exact (key i j).1
  | right i => exact (key i j).2

theorem complexify_symplecticMatrix : cx (StandardAlternatingMatrix₂ ℝ g) = StandardAlternatingMatrix₂ ℂ g := symplecticForm_map Complex.ofRealHom

theorem complexify_add₂ (A B : Mat ℝ (g + g)) : cx (A + B) = cx A + cx B := by
  ext i j; simp [cx]

theorem complexify_sub_even (A B : Mat ℝ (g + g)) : cx (A - B) = cx A - cx B := by
  ext i j; simp [cx]

theorem complexify_one_even : cx (1 : Mat ℝ (g + g)) = 1 := by
  ext i j; simp [cx, Matrix.one_apply]; split_ifs <;> simp

noncomputable def realRowSpaceMatrix (M : Mat ℂ (g + g)) : Mat ℝ (g + g) :=
  M.map Complex.re + StandardAlternatingMatrix₂ ℝ g * M.map Complex.im

theorem basePeriodMatrix_mul_realRowSpaceMatrix (M : Mat ℂ (g + g)) :
    NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (realRowSpaceMatrix M) = NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * M := by
  have hM : M = cx (M.map Complex.re) + I • cx (M.map Complex.im) := by
    ext i j; simp [cx]; rw [mul_comm I]; exact (Complex.re_add_im _).symm
  conv_rhs => rw [hM]
  rw [realRowSpaceMatrix, complexify_add₂, complexifyMatrix_mul₂, complexify_symplecticMatrix, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc, basePeriodMatrix_mul_symplecticMatrix, Matrix.smul_mul, Matrix.mul_smul]

theorem realRowSpaceMatrix_add (M N : Mat ℂ (g + g)) :
    realRowSpaceMatrix (M + N) = realRowSpaceMatrix M + realRowSpaceMatrix N := by
  unfold realRowSpaceMatrix
  rw [Matrix.map_add _ Complex.add_re, Matrix.map_add _ Complex.add_im, Matrix.mul_add]; abel

theorem realRowSpaceMatrix_smul_complexify (w : ℂ) (W : Mat ℝ (g + g)) :
    realRowSpaceMatrix (w • cx W) = (w.re • (1 : Mat ℝ (g + g)) + w.im • StandardAlternatingMatrix₂ ℝ g) * W := by
  have h1 : (w • cx W).map Complex.re = w.re • W := by ext i j; simp [cx]
  have h2 : (w • cx W).map Complex.im = w.im • W := by ext i j; simp [cx]
  rw [realRowSpaceMatrix, h1, h2, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul]

theorem realRowSpaceMatrix_real_smul (r : ℝ) (M : Mat ℂ (g + g)) : realRowSpaceMatrix (r • M) = r • realRowSpaceMatrix M := by
  have h1 : (r • M).map Complex.re = r • M.map Complex.re := by ext i j; simp
  have h2 : (r • M).map Complex.im = r • M.map Complex.im := by ext i j; simp
  rw [realRowSpaceMatrix, realRowSpaceMatrix, h1, h2, Matrix.mul_smul, smul_add]

theorem realRowSpaceMatrix_one : realRowSpaceMatrix (1 : Mat ℂ (g + g)) = 1 := by
  have h1 : (1 : Mat ℂ (g + g)).map Complex.re = 1 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have h2 : (1 : Mat ℂ (g + g)).map Complex.im = 0 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  rw [realRowSpaceMatrix, h1, h2, Matrix.mul_zero, add_zero]

theorem entryNorm_realRowSpaceMatrix_le (M : Mat ℂ (g + g)) :
    nm (realRowSpaceMatrix M) ≤ (1 + nm (StandardAlternatingMatrix₂ ℝ g)) * nm M := by
  have h1 : nm (M.map Complex.re) ≤ nm M := by
    unfold nm
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.map_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have h2 : nm (M.map Complex.im) ≤ nm M := by
    unfold nm
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.map_apply, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  unfold realRowSpaceMatrix
  have h3 := matrixNorm_mul_le₄ (StandardAlternatingMatrix₂ ℝ g) (M.map Complex.im)
  have h4 := nm_add (M.map Complex.re) (StandardAlternatingMatrix₂ ℝ g * M.map Complex.im)
  have h5 := mul_le_mul_of_nonneg_left h2 (matrixNorm_nonneg₅ (StandardAlternatingMatrix₂ ℝ g))
  nlinarith

noncomputable def alternatingConjugation (M : Mat ℝ (g + g)) : Mat ℝ (g + g) := -(StandardAlternatingMatrix₂ ℝ g * M * StandardAlternatingMatrix₂ ℝ g)

theorem alternatingConjugation_mul (M N : Mat ℝ (g + g)) : alternatingConjugation (M * N) = alternatingConjugation M * alternatingConjugation N := by
  unfold alternatingConjugation
  rw [neg_mul_neg]
  have h : StandardAlternatingMatrix₂ ℝ g * M * StandardAlternatingMatrix₂ ℝ g * (StandardAlternatingMatrix₂ ℝ g * N * StandardAlternatingMatrix₂ ℝ g) =
      StandardAlternatingMatrix₂ ℝ g * M * (StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g) * N * StandardAlternatingMatrix₂ ℝ g := by simp only [Matrix.mul_assoc]
  rw [h, symplecticForm_mul_self]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]

theorem alternatingConjugation_add (M N : Mat ℝ (g + g)) : alternatingConjugation (M + N) = alternatingConjugation M + alternatingConjugation N := by
  unfold alternatingConjugation; rw [Matrix.mul_add, Matrix.add_mul, neg_add]

theorem alternatingConjugation_smul (r : ℝ) (M : Mat ℝ (g + g)) : alternatingConjugation (r • M) = r • alternatingConjugation M := by
  unfold alternatingConjugation; rw [Matrix.mul_smul, Matrix.smul_mul, smul_neg]

theorem alternatingConjugation_one : alternatingConjugation (1 : Mat ℝ (g + g)) = 1 := by
  unfold alternatingConjugation; rw [Matrix.mul_one, symplecticForm_mul_self, neg_neg]

theorem alternatingConjugation_symplecticMatrix : alternatingConjugation (StandardAlternatingMatrix₂ ℝ g) = StandardAlternatingMatrix₂ ℝ g := by
  unfold alternatingConjugation; rw [symplecticForm_mul_self, Matrix.neg_mul, Matrix.one_mul, neg_neg]

theorem alternatingConjugation_of_commute {M : Mat ℝ (g + g)} (h : StandardAlternatingMatrix₂ ℝ g * M = M * StandardAlternatingMatrix₂ ℝ g) : alternatingConjugation M = M := by
  unfold alternatingConjugation; rw [h, Matrix.mul_assoc, symplecticForm_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]

theorem alternatingConjugation_of_anticommute {M : Mat ℝ (g + g)} (h : StandardAlternatingMatrix₂ ℝ g * M = -(M * StandardAlternatingMatrix₂ ℝ g)) :
    alternatingConjugation M = -M := by
  unfold alternatingConjugation; rw [h, Matrix.neg_mul, Matrix.mul_assoc, symplecticForm_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]

theorem entryNorm_alternatingConjugation_le (M : Mat ℝ (g + g)) :
    nm (alternatingConjugation M) ≤ nm (StandardAlternatingMatrix₂ ℝ g) * nm M * nm (StandardAlternatingMatrix₂ ℝ g) := by
  unfold alternatingConjugation
  have h : nm (-(StandardAlternatingMatrix₂ ℝ g * M * StandardAlternatingMatrix₂ ℝ g)) = nm (StandardAlternatingMatrix₂ ℝ g * M * StandardAlternatingMatrix₂ ℝ g) := by
    simp only [nm, Matrix.neg_apply, norm_neg]
  rw [h]
  exact (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _))

end MumfordTateTateForms
