import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.ComplexStructures.OddPolynomials

open Complex Matrix

namespace MumfordTateTateForms

theorem complexify_matrix_add {N : ℕ} (A B : Mat ℝ N) : cx (A + B) = cx A + cx B := by
  unfold cx; exact Matrix.map_add _ (fun a b => Complex.ofReal_add a b) _ _

theorem complexify_matrix_sub {N : ℕ} (A B : Mat ℝ N) : cx (A - B) = cx A - cx B := by
  unfold cx; exact Matrix.map_sub _ (fun a b => Complex.ofReal_sub a b) _ _

theorem complexify_matrix_neg {N : ℕ} (A : Mat ℝ N) : cx (-A) = -cx A := by
  unfold cx; exact Matrix.map_neg _ (fun a => Complex.ofReal_neg a) _

theorem abs_abs_sub_one_le_abs_sq_sub_one (x : ℝ) : |(|x| - 1)| ≤ |x ^ 2 - 1| := by
  rw [← sq_abs x]
  have hy : 0 ≤ |x| := abs_nonneg x
  rw [show |x| ^ 2 - 1 = (|x| - 1) * (|x| + 1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem exists_sign_near_of_abs_near_one (x δ : ℝ) (hx : |(|x| - 1)| ≤ δ) (hδ : δ ≤ 1 / 4) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ |(k : ℝ) - x| ≤ δ ∧ (k : ℝ) * |x| = x := by
  by_cases h : 0 ≤ x
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [abs_of_nonneg h] at hx; rw [abs_sub_comm]; simpa using hx
    · rw [abs_of_nonneg h]; simp
  · push_neg at h
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [abs_of_neg h] at hx
      have e : ((-1 : ℤ) : ℝ) - x = -x - 1 := by push_cast; ring
      rw [e]; exact hx
    · rw [abs_of_neg h]; push_cast; ring

theorem sum_int_eq_of_sum_approx_eq {J : Type} [Fintype J] {N : ℕ} (μ : Fin N → ℝ) (k : Fin N → ℤ) (δ : ℝ)
    (hk : ∀ a, |(k a : ℝ) - μ a| ≤ δ) (hδ : 2 * (Fintype.card J : ℝ) * δ < 1)
    (I I' : J → Fin N) (h : ∑ s, μ (I s) = ∑ s, μ (I' s)) :
    ∑ s, k (I s) = ∑ s, k (I' s) := by
  have hb : ∀ I : J → Fin N, |((∑ s, k (I s) : ℤ) : ℝ) - ∑ s, μ (I s)| ≤ Fintype.card J * δ := by
    intro I
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s, |(k (I s) : ℝ) - μ (I s)| ≤ ∑ _s : J, δ := Finset.sum_le_sum fun s _ => hk (I s)
      _ = Fintype.card J * δ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : |(((∑ s, k (I s)) - ∑ s, k (I' s) : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub]
    calc |((∑ s, k (I s) : ℤ) : ℝ) - ((∑ s, k (I' s) : ℤ) : ℝ)|
        ≤ |((∑ s, k (I s) : ℤ) : ℝ) - ∑ s, μ (I s)| + |∑ s, μ (I s) - ((∑ s, k (I' s) : ℤ) : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ Fintype.card J * δ + Fintype.card J * δ := by
          refine add_le_add (hb I) ?_
          rw [abs_sub_comm, h]; exact hb I'
      _ < 1 := by linarith
  have h2 : |(∑ s, k (I s)) - ∑ s, k (I' s)| < 1 := by exact_mod_cast h1
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)

theorem eigenvalue_bound_of_diagonalization {N : ℕ} {X : Mat ℝ N} {V V' : Mat ℂ N} {μ : Fin N → ℝ} (hV'V : V' * V = 1)
    (hXV : cx X = V * diagonal (fun a => I * (μ a : ℂ)) * V') (a : Fin N) :
    |μ a ^ 2 - 1| ≤ nm V' * nm (X * X + 1) * nm V := by
  have h1 : ∀ Z : Mat ℂ N, V' * (V * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hV'V, Matrix.one_mul]
  have hD : diagonal (fun a => I * (μ a : ℂ)) * diagonal (fun a => I * (μ a : ℂ)) + 1 =
      V' * cx (X * X + 1) * V := by
    rw [complexify_matrix_add, complexifyMatrix_mul₂, complexify_matrix_one, hXV]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h1, hV'V, Matrix.mul_one,
      Matrix.one_mul]
  have h2 := norm_entry_le_matrixNorm₂ (V' * cx (X * X + 1) * V) a a
  have h3 : (V' * cx (X * X + 1) * V : Mat ℂ N) a a = ((1 - μ a ^ 2 : ℝ) : ℂ) := by
    rw [← hD, Matrix.add_apply, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq]
    have e : I * (μ a : ℂ) * (I * (μ a : ℂ)) = I ^ 2 * (μ a : ℂ) ^ 2 := by ring
    rw [e, I_sq]; push_cast; ring
  rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h2
  refine h2.trans ?_
  calc nm (V' * cx (X * X + 1) * V) ≤ nm V' * nm (cx (X * X + 1)) * nm V :=
        (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _))
    _ = nm V' * nm (X * X + 1) * nm V := by rw [matrixNorm_complexify]

end MumfordTateTateForms
