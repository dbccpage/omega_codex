import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.ComplexStructures.SkewDiagonalization

open Complex Matrix

namespace MumfordTateTateForms

theorem exists_bounded_conj_skew_of_symplectic {g : ℕ} {X : Mat ℝ (g + g)} (hX : IsInSymplecticLieAlgebra X)
    (ht : ((g + g : ℕ) : ℝ) ^ 4 * (nm (StandardAlternatingMatrix₂ ℝ g) * nm (X - StandardAlternatingMatrix₂ ℝ g)) ≤ 1 / 2) :
    ∃ S S' K : Mat ℝ (g + g), S * S' = 1 ∧ S' * S = 1 ∧ X = S' * K * S ∧
      (∀ i j, K j i = -K i j) ∧ nm S ≤ 2 * ((g + g : ℕ) : ℝ) ^ 3 ∧
      nm S' ≤ 2 * ((g + g : ℕ) : ℝ) ^ 3 := by
  have hXt : Xᵀ * StandardAlternatingMatrix₂ ℝ g = -(StandardAlternatingMatrix₂ ℝ g * X) := eq_neg_of_add_eq_zero_left hX
  obtain ⟨P, hPdef⟩ : ∃ P : Mat ℝ (g + g), P = -(StandardAlternatingMatrix₂ ℝ g * X) := ⟨_, rfl⟩
  have hPt : Pᵀ = P := by
    rw [hPdef, Matrix.transpose_neg, Matrix.transpose_mul, symplecticForm_transpose, Matrix.mul_neg, neg_neg, hXt]
  have hPh : P.IsHermitian := by
    show Pᴴ = P
    rw [conjTranspose_eq_transpose_of_trivial, hPt]
  obtain ⟨O, d, hOO, hOO', hPd, hOb⟩ := real_symmetric_orthogonal_diagonalization hPh
  have hOt : star O = Oᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hnO : nm O ≤ ((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1 := entrySumNorm_le_of_entry_le hOb
  have hnO' : nm (star O) ≤ ((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1 :=
    entrySumNorm_le_of_entry_le (norm_star_entry_le_one hOb)
  have hP1 : P - 1 = -(StandardAlternatingMatrix₂ ℝ g * (X - StandardAlternatingMatrix₂ ℝ g)) := by
    rw [hPdef, Matrix.mul_sub, symplecticForm_mul_self, sub_neg_eq_add, neg_add']
  have hnP : nm (P - 1) ≤ nm (StandardAlternatingMatrix₂ ℝ g) * nm (X - StandardAlternatingMatrix₂ ℝ g) := by
    rw [hP1, entrySumNorm_neg]; exact matrixNorm_mul_le₄ _ _
  have hD1 : diagonal d - 1 = star O * (P - 1) * O := by
    have e1 : star O * P * O = diagonal d := by
      rw [hPd]
      simp only [← Matrix.mul_assoc, hOO', Matrix.one_mul]
      rw [Matrix.mul_assoc, hOO', Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.mul_one, hOO']
  have hdb : ∀ a, |d a - 1| ≤ 1 / 2 := by
    intro a
    have h1 : ‖(diagonal d - 1) a a‖ ≤ nm (diagonal d - 1) := norm_entry_le_matrixNorm₂ _ a a
    have h2 : (diagonal d - 1) a a = d a - 1 := by simp
    rw [h2, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [hD1]
    calc nm (star O * (P - 1) * O) ≤ nm (star O) * nm (P - 1) * nm O :=
          (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _))
      _ ≤ (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1) * (nm (StandardAlternatingMatrix₂ ℝ g) * nm (X - StandardAlternatingMatrix₂ ℝ g)) *
            (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1) :=
          mul_le_mul (mul_le_mul hnO' hnP (matrixNorm_nonneg₅ _) (by positivity)) hnO (matrixNorm_nonneg₅ _)
            (mul_nonneg (by positivity) (mul_nonneg (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _)))
      _ = ((g + g : ℕ) : ℝ) ^ 4 * (nm (StandardAlternatingMatrix₂ ℝ g) * nm (X - StandardAlternatingMatrix₂ ℝ g)) := by ring
      _ ≤ 1 / 2 := ht
  have hd : ∀ a, 1 / 2 ≤ d a ∧ d a ≤ 3 / 2 := fun a => by
    have := abs_le.1 (hdb a)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨s, hsdef⟩ : ∃ s : Fin (g + g) → ℝ, s = fun a => Real.sqrt (d a) := ⟨_, rfl⟩
  have hs0 : ∀ a, 0 < s a := fun a => by
    rw [hsdef]; exact Real.sqrt_pos.2 (by linarith [(hd a).1])
  have hss : ∀ a, s a * s a = d a := fun a => by
    rw [hsdef]; exact Real.mul_self_sqrt (by linarith [(hd a).1])
  have hsl : ∀ a, 1 / 2 ≤ s a := fun a => by nlinarith [hss a, hs0 a, (hd a).1]
  have hsu : ∀ a, s a ≤ 2 := fun a => by nlinarith [hss a, hs0 a, (hd a).2]
  have hsi : ∀ a, (s a)⁻¹ ≤ 2 := fun a => by
    rw [inv_le_comm₀ (hs0 a) (by norm_num)]; linarith [hsl a]
  have hss' : diagonal s * diagonal (fun a => (s a)⁻¹) = 1 := by
    have e : (fun a => s a * (s a)⁻¹) = fun _ => (1 : ℝ) :=
      funext fun a => mul_inv_cancel₀ (hs0 a).ne'
    rw [diagonal_mul_diagonal, e, diagonal_one]
  have hs's : diagonal (fun a => (s a)⁻¹) * diagonal s = 1 := by
    have e : (fun a => (s a)⁻¹ * s a) = fun _ => (1 : ℝ) :=
      funext fun a => inv_mul_cancel₀ (hs0 a).ne'
    rw [diagonal_mul_diagonal, e, diagonal_one]
  have hsd : diagonal s * diagonal s = diagonal d := by
    rw [diagonal_mul_diagonal]; exact congrArg diagonal (funext hss)
  have hMt : (star O * StandardAlternatingMatrix₂ ℝ g * O)ᵀ = -(star O * StandardAlternatingMatrix₂ ℝ g * O) := by
    rw [hOt, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symplecticForm_transpose,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hMji : ∀ i j, (star O * StandardAlternatingMatrix₂ ℝ g * O) j i = -(star O * StandardAlternatingMatrix₂ ℝ g * O) i j := fun i j => by
    have := congrFun (congrFun hMt i) j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using this
  refine ⟨diagonal s * star O, O * diagonal (fun a => (s a)⁻¹),
    diagonal s * (star O * StandardAlternatingMatrix₂ ℝ g * O) * diagonal s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star O), hOO', Matrix.one_mul, hss']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal fun a => (s a)⁻¹), hs's, Matrix.one_mul, hOO]
  · have eP : X = StandardAlternatingMatrix₂ ℝ g * P := by
      rw [hPdef, Matrix.mul_neg, ← Matrix.mul_assoc, symplecticForm_mul_self, Matrix.neg_mul, Matrix.one_mul,
        neg_neg]
    have h1 : ∀ Z : Mat ℝ (g + g), diagonal (fun a => (s a)⁻¹) * (diagonal s * Z) = Z :=
      fun Z => by rw [← Matrix.mul_assoc, hs's, Matrix.one_mul]
    have h2 : ∀ Z : Mat ℝ (g + g), diagonal s * (diagonal s * Z) = diagonal d * Z :=
      fun Z => by rw [← Matrix.mul_assoc, hsd]
    have h3 : ∀ Z : Mat ℝ (g + g), O * (star O * Z) = Z :=
      fun Z => by rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
    rw [eP, hPd]
    simp only [Matrix.mul_assoc, h1, h2, h3]
  · intro i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hMji i j]
    ring
  · calc nm (diagonal s * star O) ≤ nm (diagonal s) * nm (star O) := matrixNorm_mul_le₄ _ _
      _ ≤ (((g + g : ℕ) : ℝ) * 2) * (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1) :=
          mul_le_mul (entrySumNorm_diagonal_le fun a => by
              rw [Real.norm_eq_abs, abs_of_pos (hs0 a)]; exact hsu a)
            hnO' (matrixNorm_nonneg₅ _) (by positivity)
      _ = 2 * ((g + g : ℕ) : ℝ) ^ 3 := by ring
  · calc nm (O * diagonal (fun a => (s a)⁻¹)) ≤ nm O * nm (diagonal (fun a => (s a)⁻¹)) :=
          matrixNorm_mul_le₄ _ _
      _ ≤ (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1) * (((g + g : ℕ) : ℝ) * 2) :=
          mul_le_mul hnO (entrySumNorm_diagonal_le fun a => by
              rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hs0 a))]; exact hsi a)
            (matrixNorm_nonneg₅ _) (by positivity)
      _ = 2 * ((g + g : ℕ) : ℝ) ^ 3 := by ring

end MumfordTateTateForms
