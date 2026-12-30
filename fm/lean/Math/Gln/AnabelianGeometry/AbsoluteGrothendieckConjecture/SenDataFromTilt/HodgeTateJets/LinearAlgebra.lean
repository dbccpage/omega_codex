import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open Matrix

noncomputable section

section Alg

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem matrix_eq_conj_of_mul_eq_mul (M g D : Matrix n n K) (hg : IsUnit g) (h : M * g = g * D) :
    M = g * D * g⁻¹ := by
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  calc M = M * g * g⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = g * D * g⁻¹ := by rw [h]

theorem matrix_conj_sub_smul_one (g D : Matrix n n K) (hg : IsUnit g) (c : K) :
    g * D * g⁻¹ - c • 1 = g * (D - c • 1) * g⁻¹ := by
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ hd]

theorem matrix_conj_mul_conj (g A A' : Matrix n n K) (hg : IsUnit g) :
    g * A * g⁻¹ * (g * A' * g⁻¹) = g * (A * A') * g⁻¹ := by
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  calc g * A * g⁻¹ * (g * A' * g⁻¹) = g * A * (g⁻¹ * g) * A' * g⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = g * (A * A') * g⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem diagonal_natCast_sub_smul_one (k : n → ℕ) (c : K) :
    Matrix.diagonal (fun i => (k i : K)) - c • 1 = Matrix.diagonal (fun i => (k i : K) - c) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem idempotentOfDiagonalizable_holds : IdempotentOfEigenvaluesZeroOne := by
  intro K _ R e g k hg hk he
  set D : Matrix (Fin R) (Fin R) K := Matrix.diagonal (fun i => (k i : K)) with hDdef
  have hD : D * D = D := by
    rw [hDdef, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hk i) with h | h <;> simp [h]
  rw [matrix_eq_conj_of_mul_eq_mul e g D hg he, matrix_conj_mul_conj g D D hg, hD]

theorem matrix_conj_mul_mul (g A Z : Matrix n n K) (hg : IsUnit g) :
    g * A * g⁻¹ * (g * Z) = g * (A * Z) := by
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  calc g * A * g⁻¹ * (g * Z) = g * A * (g⁻¹ * g) * Z := by simp only [Matrix.mul_assoc]
    _ = g * (A * Z) := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one, Matrix.mul_assoc]

theorem matrix_eq_zero_of_isUnit_mul_eq_zero (g Z : Matrix n n K) (hg : IsUnit g) (h : g * Z = 0) : Z = 0 := by
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  calc Z = g⁻¹ * (g * Z) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
    _ = 0 := by rw [h, Matrix.mul_zero]

theorem offDiagBlockVanishes_holds : OffDiagBlockCornerVanishes := by
  intro K _ _ R e B g k hg he hM
  set D : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) K := Matrix.diagonal (fun i => (k i : K)) with hDdef
  set M : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) K := Matrix.fromBlocks e 0 B (e + 1) with hMdef
  have hMc := matrix_eq_conj_of_mul_eq_mul M g D hg hM
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  have he' : ∀ X : Matrix (Fin R) (Fin R) K, e * (e * X) = e * X := fun X => by
    rw [← Matrix.mul_assoc, he]
  set P : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) K := Matrix.fromBlocks e 0 0 0 with hPdef
  have h1 : M - (1 : K) • 1 = Matrix.fromBlocks (e - 1) 0 B e := by
    rw [one_smul, hMdef, ← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
    congr 1 <;> abel
  have h2 : M - (2 : K) • 1 = Matrix.fromBlocks (e - 2 • 1) 0 B (e - 1) := by
    rw [hMdef, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    congr 1
    · rw [two_smul, two_smul]; abel
    · simp
    · simp
    · rw [two_smul]; abel
  have hA : (M - (1 : K) • 1) * (M - (2 : K) • 1) * P =
      Matrix.fromBlocks 0 0 (-((1 - e) * B * e)) 0 := by
    rw [h1, h2, hPdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        he, he', Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul,
        Matrix.mul_zero, two_smul]
      abel
    · simp
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        he, he', Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul,
        Matrix.mul_zero, two_smul, neg_sub]
      abel
    · simp
  have hB : (M - (1 : K) • 1) * ((M - (1 : K) • 1) * (M - (2 : K) • 1) * P) = 0 := by
    rw [hA, h1, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
    congr 1
    · simp
    · simp
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        he, he', Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg,
        Matrix.neg_mul, neg_sub]
      abel
    · simp
  set Y := g⁻¹ * P with hY
  set D1 : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) K := Matrix.diagonal (fun i => (k i : K) - 1)
  set D2 : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) K := Matrix.diagonal (fun i => (k i : K) - 2)
  have hconj1 : M - (1 : K) • 1 = g * D1 * g⁻¹ := by
    rw [hMc, matrix_conj_sub_smul_one g D hg, hDdef, diagonal_natCast_sub_smul_one]
  have hconj2 : M - (2 : K) • 1 = g * D2 * g⁻¹ := by
    rw [hMc, matrix_conj_sub_smul_one g D hg, hDdef, diagonal_natCast_sub_smul_one]
  have hPY : P = g * Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  have hB' : D1 * (D1 * (D2 * Y)) = 0 := by
    have := hB
    rw [hconj1, hconj2, hPY, Matrix.mul_assoc (g * D1 * g⁻¹) (g * D2 * g⁻¹) (g * Y),
      matrix_conj_mul_mul g D2 Y hg, matrix_conj_mul_mul g D1 _ hg, matrix_conj_mul_mul g D1 _ hg] at this
    exact matrix_eq_zero_of_isUnit_mul_eq_zero g _ hg this
  have hC : D1 * (D2 * Y) = 0 := by
    ext i j
    have := congrFun (congrFun hB' i) j
    simp only [D1, D2, Matrix.diagonal_mul, Matrix.zero_apply] at this ⊢
    rcases mul_eq_zero.1 this with h | h
    · simp [h]
    · exact h
  have hfin : (M - (1 : K) • 1) * (M - (2 : K) • 1) * P = 0 := by
    rw [hconj1, hconj2, hPY, Matrix.mul_assoc (g * D1 * g⁻¹) (g * D2 * g⁻¹) (g * Y),
      matrix_conj_mul_mul g D2 Y hg, matrix_conj_mul_mul g D1 _ hg, hC, Matrix.mul_zero]
  rw [hA, ← Matrix.fromBlocks_zero] at hfin
  have := (Matrix.fromBlocks_inj.1 hfin).2.2.1
  rw [neg_eq_zero] at this
  exact this

end Alg

end

end AbsoluteGrothendieck.SenDataFromTilt.J
