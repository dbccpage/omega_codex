import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.RoundingDenominatorsCred

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

theorem cred_sqrt {Y : Mat ℝ g} (hY : Y.PosDef) : ∃ A0 : Mat ℝ g, A0ᵀ * Y * A0 = 1 := by
  classical
  have hD : ((hY.1.eigenvectorUnitary : Mat ℝ g))ᵀ * Y * (hY.1.eigenvectorUnitary : Mat ℝ g)
      = diagonal hY.1.eigenvalues := by
    have := hY.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id] using this
  refine ⟨(hY.1.eigenvectorUnitary : Mat ℝ g) *
    diagonal (fun i => (Real.sqrt (hY.1.eigenvalues i))⁻¹), ?_⟩
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc _ = diagonal (fun i => (Real.sqrt (hY.1.eigenvalues i))⁻¹) *
        (((hY.1.eigenvectorUnitary : Mat ℝ g))ᵀ * Y * (hY.1.eigenvectorUnitary : Mat ℝ g)) *
        diagonal (fun i => (Real.sqrt (hY.1.eigenvalues i))⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i
      have hl := hY.eigenvalues_pos i
      have hs := Real.mul_self_sqrt hl.le
      have hs0 : 0 < Real.sqrt (hY.1.eigenvalues i) := Real.sqrt_pos.mpr hl
      field_simp
      linarith

theorem cred_col {Ω : Mat ℂ g} {R0 : ℝ} (hR : Reg R0 Ω) {A0 : Mat ℝ g}
    (hA : A0ᵀ * Ω.map im * A0 = 1) (i j : Fin g) : |A0 i j| ≤ 1 + R0 := by
  have h := hR (fun k => A0 k j)
  have e : (fun k => A0 k j) ⬝ᵥ (Ω.map im *ᵥ fun k => A0 k j) = 1 := by
    have := congrFun (congrFun hA j) j
    rw [Matrix.one_apply_eq] at this
    rw [← this]
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [e, mul_one] at h
  have h2 : A0 i j * A0 i j ≤ (fun k => A0 k j) ⬝ᵥ (fun k => A0 k j) := by
    simp only [dotProduct]
    exact Finset.single_le_sum (f := fun k => A0 k j * A0 k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h3 : |A0 i j| ≤ 1 + A0 i j * A0 i j := by
    nlinarith [abs_nonneg (A0 i j), abs_mul_abs_self (A0 i j)]
  linarith

theorem cred_nm_le {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b ℝ) (c : ℝ)
    (h : ∀ i j, |M i j| ≤ c) : nm M ≤ (Fintype.card a * Fintype.card b : ℝ) * c := by
  unfold nm
  calc ∑ i, ∑ j, ‖M i j‖ ≤ ∑ _i : a, ∑ _j : b, c :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [Real.norm_eq_abs]; exact h i j
    _ = _ := by simp [Finset.sum_const]; ring

theorem cred_cx_sub {n : ℕ} (A B : Mat ℝ n) : cx (A - B) = cx A - cx B := by ext; simp [cx]
theorem cred_cx_add {n : ℕ} (A B : Mat ℝ n) : cx (A + B) = cx A + cx B := by ext; simp [cx]
theorem cred_cx_tr {n : ℕ} (A : Mat ℝ n) : cx Aᵀ = (cx A)ᵀ := by ext; simp [cx]
theorem cred_cx_one {n : ℕ} : cx (1 : Mat ℝ n) = 1 := by
  ext i j; simp only [cx, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

theorem cred_mul3 {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ A)
    (h2 : b ≤ B) (h3 : c ≤ C) : a * b * c ≤ A * B * C := by
  have hA : 0 ≤ A := ha.trans h1
  have hB : 0 ≤ B := hb.trans h2
  exact mul_le_mul (mul_le_mul h1 h2 hb hA) h3 hc (mul_nonneg hA hB)

theorem cred_err (X Y A0 Bm X' : Mat ℝ g) (K δ : ℝ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hA : A0ᵀ * Y * A0 = 1) (hB : ∀ i j, |Bm i j - A0 i j| ≤ δ) (hX : ∀ i j, |X' i j - X i j| ≤ δ)
    (hAK : ∀ i j, |A0 i j| ≤ K) (hYK : ∀ i j, |Y i j| ≤ K) :
    nm ((cx Bm)ᵀ * (cx X + I • cx Y - cx X') * cx Bm - I • 1) ≤ 7 * (g : ℝ) ^ 6 * K ^ 2 * δ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (g : ℝ) * g := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have eq : (cx Bm)ᵀ * (cx X + I • cx Y - cx X') * cx Bm - I • 1
      = cx (Bmᵀ * (X - X') * Bm) + I • cx ((Bm - A0)ᵀ * Y * Bm + A0ᵀ * Y * (Bm - A0)) := by
    have e2 : (Bm - A0)ᵀ * Y * Bm + A0ᵀ * Y * (Bm - A0) = Bmᵀ * Y * Bm - 1 := by
      rw [← hA, Matrix.transpose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e2]
    clear e2 hB hX hAK hYK hA hK hδ0 hδ hN0 hN
    simp only [cred_cx_add, cred_cx_sub, complexifyMatrix_mul₂, cred_cx_tr, cred_cx_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub]
    abel
  rw [eq]
  have hc : ((Fintype.card (Fin g) : ℝ) * Fintype.card (Fin g)) = N := by rw [hN, Fintype.card_fin]
  have hBm : nm Bm ≤ N * (2 * K) := by
    rw [← hc]; apply cred_nm_le; intro i j
    have := hB i j; have := hAK i j
    calc |Bm i j| = |(Bm i j - A0 i j) + A0 i j| := by ring_nf
      _ ≤ |Bm i j - A0 i j| + |A0 i j| := abs_add_le _ _
      _ ≤ 2 * K := by linarith
  have hXX : nm (X - X') ≤ N * δ := by
    rw [← hc]; apply cred_nm_le; intro i j
    rw [Matrix.sub_apply, abs_sub_comm]; exact hX i j
  have hBA : nm (Bm - A0) ≤ N * δ := by
    rw [← hc]; apply cred_nm_le; intro i j
    rw [Matrix.sub_apply]; exact hB i j
  have hA0 : nm A0 ≤ N * K := by rw [← hc]; exact cred_nm_le _ _ hAK
  have hY0 : nm Y ≤ N * K := by rw [← hc]; exact cred_nm_le _ _ hYK
  have m3 : ∀ (P Q R : Mat ℝ g), nm (P * Q * R) ≤ nm P * nm Q * nm R := fun P Q R =>
    (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _))
  have t1 : nm (Bmᵀ * (X - X') * Bm) ≤ (N * (2 * K)) * (N * δ) * (N * (2 * K)) := by
    refine (m3 _ _ _).trans ?_
    rw [matrixNorm_transpose]
    exact cred_mul3 (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _) hBm hXX hBm
  have t2 : nm ((Bm - A0)ᵀ * Y * Bm + A0ᵀ * Y * (Bm - A0)) ≤
      (N * δ) * (N * K) * (N * (2 * K)) + (N * K) * (N * K) * (N * δ) := by
    refine (nm_add _ _).trans (add_le_add ((m3 _ _ _).trans ?_) ((m3 _ _ _).trans ?_))
    · rw [matrixNorm_transpose]
      exact cred_mul3 (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _) hBA hY0 hBm
    · rw [matrixNorm_transpose]
      exact cred_mul3 (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _) hA0 hY0 hBA
  have hI : ‖(I : ℂ)‖ = 1 := by simp
  calc _ ≤ nm (cx (Bmᵀ * (X - X') * Bm)) + nm (I • cx ((Bm - A0)ᵀ * Y * Bm + A0ᵀ * Y * (Bm - A0))) :=
        nm_add _ _
    _ ≤ nm (Bmᵀ * (X - X') * Bm) + nm ((Bm - A0)ᵀ * Y * Bm + A0ᵀ * Y * (Bm - A0)) := by
        rw [matrixNorm_complexify]
        gcongr
        calc _ ≤ ‖(I : ℂ)‖ * nm (cx ((Bm - A0)ᵀ * Y * Bm + A0ᵀ * Y * (Bm - A0))) := nm_smul _ _
          _ = _ := by rw [hI, one_mul, matrixNorm_complexify]
    _ ≤ (N * (2 * K)) * (N * δ) * (N * (2 * K)) +
        ((N * δ) * (N * K) * (N * (2 * K)) + (N * K) * (N * K) * (N * δ)) := add_le_add t1 t2
    _ = 7 * (g : ℝ) ^ 6 * K ^ 2 * δ := by rw [hN]; ring

end MumfordTateTateForms
