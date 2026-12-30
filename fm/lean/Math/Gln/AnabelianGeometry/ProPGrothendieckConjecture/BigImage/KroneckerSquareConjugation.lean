import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.ConjugationStableSets

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker

section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]

def kroneckerSquareConj (g : RingAut K × GL m K) (Z : Matrix (m × m) (m × m) K) : Matrix (m × m) (m × m) K :=
  ((g.2 : Matrix m m K) ⊗ₖ ((g.2⁻¹ : GL m K) : Matrix m m K)ᵀ) * Z.map g.1 *
    (((g.2⁻¹ : GL m K) : Matrix m m K) ⊗ₖ (g.2 : Matrix m m K)ᵀ)
def kroneckerSquareConjInv (g : RingAut K × GL m K) (Z : Matrix (m × m) (m × m) K) : Matrix (m × m) (m × m) K :=
  ((((g.2⁻¹ : GL m K) : Matrix m m K) ⊗ₖ (g.2 : Matrix m m K)ᵀ) * Z *
    ((g.2 : Matrix m m K) ⊗ₖ ((g.2⁻¹ : GL m K) : Matrix m m K)ᵀ)).map g.1.symm

theorem kroneckerSquareConj_zero (g : RingAut K × GL m K) : kroneckerSquareConj g 0 = 0 := by simp [kroneckerSquareConj]
theorem kroneckerSquareConjInv_zero (g : RingAut K × GL m K) : kroneckerSquareConjInv g 0 = 0 := by simp [kroneckerSquareConjInv]
theorem kroneckerSquareConj_add (g : RingAut K × GL m K) (x y) : kroneckerSquareConj g (x + y) = kroneckerSquareConj g x + kroneckerSquareConj g y := by
  unfold kroneckerSquareConj; rw [Matrix.map_add _ (map_add g.1), mul_add, add_mul]
theorem kroneckerSquareConjInv_add (g : RingAut K × GL m K) (x y) : kroneckerSquareConjInv g (x + y) = kroneckerSquareConjInv g x + kroneckerSquareConjInv g y := by
  unfold kroneckerSquareConjInv; rw [mul_add, add_mul, Matrix.map_add _ (map_add g.1.symm)]
theorem kroneckerSquareConj_smul (g : RingAut K × GL m K) (c : K) (x) : kroneckerSquareConj g (c • x) = g.1 c • kroneckerSquareConj g x := by
  have : (c • x).map g.1 = g.1 c • x.map g.1 := by ext; simp
  unfold kroneckerSquareConj; rw [this, Matrix.mul_smul, Matrix.smul_mul]
theorem kroneckerSquareConjInv_smul (g : RingAut K × GL m K) (c : K) (x) : kroneckerSquareConjInv g (c • x) = g.1.symm c • kroneckerSquareConjInv g x := by
  unfold kroneckerSquareConjInv; rw [Matrix.mul_smul, Matrix.smul_mul]; ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
theorem kroneckerSquareConj_kronecker_adjugate (g : RingAut K × GL m K) (a : Matrix m m K) :
    kroneckerSquareConj g (a ⊗ₖ a.adjugateᵀ) = cj g a ⊗ₖ (cj g a).adjugateᵀ := by
  have hPQ : (g.2 : Matrix m m K) * ((g.2⁻¹ : GL m K) : Matrix m m K) = 1 := by simp
  have hQP : ((g.2⁻¹ : GL m K) : Matrix m m K) * (g.2 : Matrix m m K) = 1 := by simp
  have hmap : a.adjugate.map g.1 = (a.map g.1).adjugate := by
    have := RingHom.map_adjugate (g.1 : K →+* K) a; simpa using this
  have hadj : (cj g a).adjugate =
      (g.2 : Matrix m m K) * (a.map g.1).adjugate * ((g.2⁻¹ : GL m K) : Matrix m m K) := by
    rw [semilinear_conj_apply]; exact adjugate_conj_of_inverse hPQ hQP _
  unfold kroneckerSquareConj
  rw [hadj, semilinear_conj_apply, kronecker_map_ringEquiv, Matrix.transpose_map, hmap]
  simp only [← Matrix.mul_kronecker_mul, Matrix.transpose_mul, mul_assoc]

theorem kroneckerSquareConj_adjointKroneckerMatrix (g : RingAut K × GL m K) (X : Matrix m m K) : kroneckerSquareConj g (adjointKroneckerMatrix X) = adjointKroneckerMatrix (cj g X) := by
  have hPQ : (g.2 : Matrix m m K) * ((g.2⁻¹ : GL m K) : Matrix m m K) = 1 := by simp
  have hT : ((g.2⁻¹ : GL m K) : Matrix m m K)ᵀ * (g.2 : Matrix m m K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hm : (adjointKroneckerMatrix X).map g.1 = adjointKroneckerMatrix (X.map g.1) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases h1 : j = l <;> by_cases h2 : i = k <;> simp [adjointKroneckerMatrix, Matrix.one_apply, h1, h2]
  unfold kroneckerSquareConj
  rw [hm, semilinear_conj_apply]
  unfold adjointKroneckerMatrix
  simp only [mul_sub, sub_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, hPQ, hT,
    Matrix.transpose_mul, mul_assoc]
end

end ProPGrothendieck.BigImage₂
