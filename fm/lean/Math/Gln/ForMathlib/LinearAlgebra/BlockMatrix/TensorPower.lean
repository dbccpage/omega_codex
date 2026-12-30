import Gln.ForMathlib.LinearAlgebra.MatrixPolynomial
import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalMinors
import Gln.ForMathlib.LinearAlgebra.Rank.Basic

open Function

namespace Matrix

variable {R : Type*} [CommRing R] {κ a b c : Type*} [Fintype κ]

variable (κ) in
def tensorPower (V : Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  of fun I J ↦ ∏ k, V (I k) (J k)

variable [DecidableEq κ]

variable (κ) in
theorem tensorPower_mul [Fintype b] (V : Matrix a b R) (W : Matrix b c R) :
    (V * W).tensorPower κ = V.tensorPower κ * W.tensorPower κ := by
  ext I J
  simp [tensorPower, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq κ] in
theorem tensorPower_one [DecidableEq a] : tensorPower κ (1 : Matrix a a R) = 1 := by
  ext I J
  simp [tensorPower, Matrix.one_apply, Fintype.prod_boole, funext_iff]

theorem tensorPower_zero [DecidableEq a] (g : Matrix a a R) : g.tensorPower (Fin 0) = 1 :=
  ext (by simp [tensorPower, Unique.forall_iff])

variable [Fintype a]

open scoped Kronecker in
variable (a R) in
theorem exists_tensorPower_succ_eq_conj_kronecker [DecidableEq a] (r : ℕ) :
    ∃ A : Matrix (a × (Fin r → a)) (Fin (r + 1) → a) R, A * Aᵀ = 1 ∧ Injective A.mulVec ∧
      ∀ g : Matrix a a R, g.tensorPower (Fin (r + 1)) = Aᵀ * (g ⊗ₖ g.tensorPower (Fin r)) * A := by
  let e := (Fin.consEquiv fun _ : Fin (r + 1) ↦ a).symm
  refine ⟨submatrix 1 (Equiv.refl _) e, by simp, ?_, fun g ↦ ?_⟩
  · simpa [Injective, submatrix_mulVec_equiv] using e.symm.surjective.injective_comp_right
  · rw [mul_submatrix_one, transpose_submatrix, transpose_one, one_submatrix_mul]
    exact ext fun _ _ ↦ Fin.prod_univ_succ _

theorem tensorPower_mulVec_maximalMinor (g : Matrix b a R) (A : Matrix κ a R) :
    g.tensorPower κ *ᵥ A.maximalMinor = (A * gᵀ).maximalMinor := by
  ext I
  simp [maximalMinor, mulVec, dotProduct, tensorPower, det_apply', Matrix.mul_apply, mul_comm,
    Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib, Finset.sum_comm (α := Equiv.Perm κ),
    mul_assoc]

end Matrix
