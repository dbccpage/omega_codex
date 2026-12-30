import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationAtPlace
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem P_row_bot {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i l : Fin n) (hi : n - r ≤ i.val) :
    (upperLeftBlockEmbed n a * Q.splitLocalYElement n r bM bF) i l = if l = i then 1 else 0 := by
  have hir : ¬ i.val < r := by omega
  rw [Matrix.mul_apply]
  simp only [upperLeftBlockEmbed, QS.splitLocalYElement, Matrix.of_apply, hir, false_and, dite_false]
  rw [Finset.sum_eq_single i]
  · simp only [if_true, one_mul]
    by_cases h : i = l
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
      rw [dif_neg]
      push Not; intro _ _; exact hi
  · intro c _ hc; rw [if_neg (Ne.symm hc)]; simp
  · simp

theorem baseProduct_row_bot {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (a : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i j : Fin r) :
    (blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a * Q.splitLocalYElement n r bM bF)) ⟨n - r + i.val, by omega⟩ ⟨j.val, by omega⟩ = a i j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
  · have h1 : ¬ (n - r + i.val < r) := by omega
    have h2 : n - r ≤ n - r + i.val := by omega
    have h3 : n - r + i.val = i.val + (n - r) := by omega
    have h1' : ¬ (i.val + (n - r) < r) := by omega
    have h2' : n - r ≤ i.val + (n - r) := by omega
    simp only [blockSwapMatrix, Matrix.of_apply, h3, h1', h2', if_false, if_true]
    rw [one_mul, Matrix.mul_apply, Finset.sum_eq_single ⟨j.val, by omega⟩]
    · simp [upperLeftBlockEmbed, QS.splitLocalYElement]
    · intro c _ hc
      simp only [QS.splitLocalYElement, Matrix.of_apply]
      rw [if_neg (by intro h; exact hc h), dif_neg (by intro h; exact h.2.1 (by simp))]
      simp
    · simp
  · intro c _ hc
    have h1 : ¬ (n - r + i.val < r) := by omega
    simp only [blockSwapMatrix, Matrix.of_apply, h1, if_false]
    rw [if_pos (by omega), if_neg]
    · simp
    · intro h; apply hc; ext; simp at h ⊢; omega
  · simp
theorem s0_sq {K : Type} [Field K] (n r : ℕ) (hr : 2 * r < n) : blockSwapMatrix (K := K) n r * blockSwapMatrix n r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < r
  · rw [Finset.sum_eq_single ⟨i.val + (n - r), by omega⟩]
    · have h1 : ¬ (i.val + (n - r) < r) := by omega
      have h2 : n - r ≤ i.val + (n - r) := by omega
      simp only [blockSwapMatrix, Matrix.of_apply, hi, h1, h2, if_true, if_false, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij]
        rw [if_neg]; intro h; apply hij; ext; omega
    · intro c _ hc; simp only [blockSwapMatrix, Matrix.of_apply, hi, if_true]
      rw [if_neg (by intro h; apply hc; ext; simp; omega)]; simp
    · simp
  · by_cases hi2 : n - r ≤ i.val
    · rw [Finset.sum_eq_single ⟨i.val - (n - r), by omega⟩]
      · have h1 : i.val - (n - r) < r := by omega
        simp only [blockSwapMatrix, Matrix.of_apply, hi, hi2, h1, if_true, if_false]
        rw [if_pos (by omega)]
        by_cases hij : i = j
        · subst hij; simp; omega
        · rw [if_neg hij]; simp only [one_mul]
          split_ifs with h <;> first | rfl | (exfalso; apply hij; ext; omega)
      · intro c _ hc; simp only [blockSwapMatrix, Matrix.of_apply, hi, hi2, if_true, if_false]
        rw [if_neg (by intro h; apply hc; ext; simp; omega)]; simp
      · simp
    · rw [Finset.sum_eq_single i]
      · simp only [blockSwapMatrix, Matrix.of_apply, hi, hi2, if_true, if_false, one_mul]
      · intro c _ hc; simp only [blockSwapMatrix, Matrix.of_apply, hi, hi2, if_false]; rw [if_neg (Ne.symm hc)]; simp
      · simp
theorem row_of_mul {K : Type} [Field K] {n : ℕ} (P g : Matrix (Fin n) (Fin n) K) (i : Fin n)
    (hP : ∀ l, P i l = if l = i then 1 else 0) (j : Fin n) : (P * g) i j = g i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hP, if_pos rfl, one_mul]
  · intro c _ hc; rw [hP, if_neg hc, zero_mul]
  · simp

theorem cancel3 {K : Type} [Field K] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det) :
    A * (A⁻¹ * B * C) = B * C := by
  rw [Matrix.mul_assoc A⁻¹ B C, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]

theorem g_blocks {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF bF' : QL.OffBlockIndex n r → Q.x.K)
    (hg : IsUnit ((upperLeftBlockEmbed n a₁ * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂ * Q.splitLocalYElement n r 0 bF')).det) (i j : Fin r) :
    ((upperLeftBlockEmbed n a₁ * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a₂ * Q.splitLocalYElement n r 0 bF')) ⟨n - r + i.val, by omega⟩ ⟨j.val, by omega⟩
      = a₂ i j ∧
    ((upperLeftBlockEmbed n a₁ * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a₂ * Q.splitLocalYElement n r 0 bF'))⁻¹ ⟨n - r + i.val, by omega⟩
      ⟨j.val, by omega⟩ = a₁ i j := by
  set P₁ := upperLeftBlockEmbed n a₁ * Q.splitLocalYElement n r bM bF with hP₁
  set P₂ := upperLeftBlockEmbed n a₂ * Q.splitLocalYElement n r 0 bF' with hP₂
  have hdet := hg
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have h1 : IsUnit P₁⁻¹.det := by
    have := hdet.ne_zero; rw [isUnit_iff_ne_zero]; intro h0; apply this; rw [h0]; simp
  have h2 : IsUnit P₂.det := by
    have := hdet.ne_zero; rw [isUnit_iff_ne_zero]; intro h0; apply this; rw [h0]; simp
  have h1' : IsUnit P₁.det := (Matrix.isUnit_nonsing_inv_det_iff).mp h1
  have hi : n - r ≤ (⟨n - r + i.val, by omega⟩ : Fin n).val := by simp
  constructor
  · have h := row_of_mul P₁ (P₁⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₂) _
      (fun l => P_row_bot Q n r (by omega) a₁ bM bF _ l hi) ⟨j.val, by omega⟩
    rw [cancel3 _ _ _ h1'] at h
    rw [← h]
    exact baseProduct_row_bot Q n r hr a₂ 0 bF' i j
  · have hinv : (P₁⁻¹ * blockSwapMatrix n r * P₂)⁻¹ = P₂⁻¹ * blockSwapMatrix n r * P₁ := by
      apply Matrix.inv_eq_right_inv
      calc P₁⁻¹ * blockSwapMatrix n r * P₂ * (P₂⁻¹ * blockSwapMatrix n r * P₁)
          = P₁⁻¹ * blockSwapMatrix n r * (P₂ * P₂⁻¹) * blockSwapMatrix n r * P₁ := by simp only [Matrix.mul_assoc]
        _ = P₁⁻¹ * (blockSwapMatrix n r * blockSwapMatrix n r) * P₁ := by
            rw [Matrix.mul_nonsing_inv _ h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [s0_sq n r hr, Matrix.mul_one, Matrix.nonsing_inv_mul _ h1']
    rw [hinv]
    have h := row_of_mul P₂ (P₂⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₁) _
      (fun l => P_row_bot Q n r (by omega) a₂ 0 bF' _ l hi) ⟨j.val, by omega⟩
    rw [cancel3 _ _ _ h2] at h
    rw [← h]
    exact baseProduct_row_bot Q n r hr a₁ bM bF i j
end ArtinGaloisProofs.SplitLocalKernelBlocks
