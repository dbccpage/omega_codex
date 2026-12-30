import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.ComplexStructures.ConjugateToSkew

open Complex Matrix

namespace MumfordTateTateForms

theorem complexify_matrix_one {N : ℕ} : cx (1 : Mat ℝ N) = 1 := by
  unfold cx
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

theorem exists_complex_diagonalization_with_const (g : ℕ) : ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ X : Mat ℝ (g + g), IsInSymplecticLieAlgebra X →
    nm (X - StandardAlternatingMatrix₂ ℝ g) ≤ ε₀ → ∃ V V' : Mat ℂ (g + g), ∃ μ : Fin (g + g) → ℝ, V * V' = 1 ∧
      V' * V = 1 ∧ cx X = V * diagonal (fun a => I * (μ a : ℂ)) * V' ∧ nm V ≤ C ∧ nm V' ≤ C := by
  have hE0 : 0 ≤ nm (StandardAlternatingMatrix₂ ℝ g) := matrixNorm_nonneg₅ _
  have hA : 0 < ((g + g : ℕ) : ℝ) ^ 4 * nm (StandardAlternatingMatrix₂ ℝ g) + 1 := by positivity
  refine ⟨1 / (2 * (((g + g : ℕ) : ℝ) ^ 4 * nm (StandardAlternatingMatrix₂ ℝ g) + 1)), by positivity,
    2 * ((g + g : ℕ) : ℝ) ^ 5 + 1, by positivity, fun X hX hXE => ?_⟩
  have ht : ((g + g : ℕ) : ℝ) ^ 4 * (nm (StandardAlternatingMatrix₂ ℝ g) * nm (X - StandardAlternatingMatrix₂ ℝ g)) ≤ 1 / 2 := by
    have h0 := matrixNorm_nonneg₅ (X - StandardAlternatingMatrix₂ ℝ g)
    have h1 : ((g + g : ℕ) : ℝ) ^ 4 * (nm (StandardAlternatingMatrix₂ ℝ g) * nm (X - StandardAlternatingMatrix₂ ℝ g)) ≤
        (((g + g : ℕ) : ℝ) ^ 4 * nm (StandardAlternatingMatrix₂ ℝ g) + 1) * nm (X - StandardAlternatingMatrix₂ ℝ g) := by nlinarith
    refine h1.trans ((mul_le_mul_of_nonneg_left hXE hA.le).trans (le_of_eq ?_))
    field_simp
  obtain ⟨S, S', K, hSS', hS'S, hXK, hK, hnS, hnS'⟩ := exists_bounded_conj_skew_of_symplectic hX ht
  obtain ⟨U, μ, hUU, hUU', hKU, hUb⟩ := skew_unitary_diagonalization hK
  have hnU : nm U ≤ ((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1 := entrySumNorm_le_of_entry_le hUb
  have hnU' : nm (star U) ≤ ((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1 :=
    entrySumNorm_le_of_entry_le (norm_star_entry_le_one hUb)
  have e5 : 2 * ((g + g : ℕ) : ℝ) ^ 3 * (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1) =
      2 * ((g + g : ℕ) : ℝ) ^ 5 := by ring
  refine ⟨cx S' * U, star U * cx S, μ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, ← complexifyMatrix_mul₂, hS'S, complexify_matrix_one]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cx S), ← complexifyMatrix_mul₂, hSS', complexify_matrix_one, Matrix.one_mul,
      hUU']
  · rw [hXK, complexifyMatrix_mul₂, complexifyMatrix_mul₂, hKU]
    simp only [Matrix.mul_assoc]
  · calc nm (cx S' * U) ≤ nm (cx S') * nm U := matrixNorm_mul_le₄ _ _
      _ ≤ 2 * ((g + g : ℕ) : ℝ) ^ 3 * (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1) := by
          rw [matrixNorm_complexify]; exact mul_le_mul hnS' hnU (matrixNorm_nonneg₅ _) (by positivity)
      _ ≤ 2 * ((g + g : ℕ) : ℝ) ^ 5 + 1 := by rw [e5]; linarith
  · calc nm (star U * cx S) ≤ nm (star U) * nm (cx S) := matrixNorm_mul_le₄ _ _
      _ ≤ (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) * 1) * (2 * ((g + g : ℕ) : ℝ) ^ 3) := by
          rw [matrixNorm_complexify]; exact mul_le_mul hnU' hnS (matrixNorm_nonneg₅ _) (by positivity)
      _ ≤ 2 * ((g + g : ℕ) : ℝ) ^ 5 + 1 := by rw [mul_comm, e5]; linarith

theorem aeval_conj_of_two_sided_inverse {R A : Type} [CommRing R] [Ring A] [Algebra R A] {V V' D : A}
    (hVV' : V * V' = 1) (hV'V : V' * V = 1) (p : Polynomial R) :
    Polynomial.aeval (V * D * V') p = V * Polynomial.aeval D p * V' := by
  have hpow : ∀ i : ℕ, (V * D * V') ^ i = V * D ^ i * V' := by
    intro i
    induction i with
    | zero => simp [hVV']
    | succ i ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc V' V, hV'V, one_mul]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range D]
  simp only [hpow, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

theorem aeval_complex_diagonal {N : ℕ} (c : Fin N → ℂ) (p : Polynomial ℝ) :
    Polynomial.aeval (diagonal c) p = diagonal (fun a => Polynomial.aeval (c a) p) := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, diagonal_pow]
  · simp [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, diagonal_pow, diagonal_apply, h]

theorem transpose_aeval_mul_eq_mul_aeval₂ {N : ℕ} {E Z : Mat ℝ N} (hZ : Zᵀ * E = E * Z) (h : Polynomial ℝ) :
    (Polynomial.aeval Z h)ᵀ * E = E * Polynomial.aeval Z h := by
  have hp : ∀ k : ℕ, Zᵀ ^ k * E = E * Z ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  induction h using Polynomial.induction_on' with
  | add p q hp' hq' => rw [map_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hp', hq']
  | monomial k a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.transpose_smul, Matrix.transpose_pow,
      Matrix.smul_mul, hp, Matrix.mul_smul]

theorem mul_aeval_comm_of_mul_comm {N : ℕ} {X Z : Mat ℝ N} (hXZ : X * Z = Z * X) (h : Polynomial ℝ) :
    X * Polynomial.aeval Z h = Polynomial.aeval Z h * X := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul,
      (Commute.pow_right (hXZ : Commute X Z) k).eq]

theorem symplecticLie_aeval_odd_polynomial {g : ℕ} {X : Mat ℝ (g + g)} (hX : IsInSymplecticLieAlgebra X) (h : Polynomial ℝ) :
    IsInSymplecticLieAlgebra (Polynomial.aeval X (Polynomial.X * h.comp (Polynomial.X ^ 2))) := by
  have hXt : Xᵀ * StandardAlternatingMatrix₂ ℝ g = -(StandardAlternatingMatrix₂ ℝ g * X) := eq_neg_of_add_eq_zero_left hX
  rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have hZ : (X ^ 2)ᵀ * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * X ^ 2 := by
    rw [Matrix.transpose_pow, pow_two, pow_two, Matrix.mul_assoc, hXt, Matrix.mul_neg,
      ← Matrix.mul_assoc, hXt, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hYE := transpose_aeval_mul_eq_mul_aeval₂ hZ h
  have hc := mul_aeval_comm_of_mul_comm (Commute.self_pow X 2).eq h
  show (X * Polynomial.aeval (X ^ 2) h)ᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * (X * Polynomial.aeval (X ^ 2) h) = 0
  have e : (X * Polynomial.aeval (X ^ 2) h)ᵀ * StandardAlternatingMatrix₂ ℝ g =
      -(StandardAlternatingMatrix₂ ℝ g * (X * Polynomial.aeval (X ^ 2) h)) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc _ Xᵀ, hXt, Matrix.mul_neg, ← Matrix.mul_assoc _ (StandardAlternatingMatrix₂ ℝ g),
      hYE, Matrix.mul_assoc (StandardAlternatingMatrix₂ ℝ g), ← hc]
  rw [e, neg_add_cancel]

theorem complexify_matrix_aeval {N : ℕ} (X : Mat ℝ N) (q : Polynomial ℝ) :
    cx (Polynomial.aeval X q) = Polynomial.aeval (cx X) q := by
  have h := Polynomial.aeval_algHom_apply (Complex.ofRealAm.mapMatrix (m := Fin N)) X q
  simpa [AlgHom.mapMatrix_apply, cx] using h.symm

theorem aeval_odd_polynomial_imaginary (h : Polynomial ℝ) (x : ℝ) :
    Polynomial.aeval (I * (x : ℂ)) (Polynomial.X * h.comp (Polynomial.X ^ 2)) =
      I * (x : ℂ) * ((h.eval (-(x ^ 2)) : ℝ) : ℂ) := by
  have e : (I * (x : ℂ)) ^ 2 = algebraMap ℝ ℂ (-(x ^ 2)) := by
    rw [Complex.coe_algebraMap, mul_pow, I_sq]; push_cast; ring
  rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, e,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap]

end MumfordTateTateForms
