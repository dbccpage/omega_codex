import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.LeftEigenvectors

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

section
variable {ka κ k : Type} [Field ka] [Field κ] [Algebra ka κ] [Field k] [Algebra ka k] {ι : Type} [Fintype ι]
  [DecidableEq ι] (c : Module.Basis ι ka κ)

theorem mul_leftMulMatrix_eq_diagonal_mul (eqv : ι ≃ (κ →ₐ[ka] k)) (u : κ) :
    (Matrix.of fun r j => eqv r (c j)) * (Algebra.leftMulMatrix c u).map (algebraMap ka k) =
      Matrix.diagonal (fun r => eqv r u) * Matrix.of fun r j => eqv r (c j) := by
  ext r l
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]
  exact sum_algHom_mul_leftMulMatrix c (eqv r) u l

theorem det_algHom_basis_matrix_ne_zero (eqv : ι ≃ (κ →ₐ[ka] k)) : (Matrix.of fun r j => eqv r (c j)).det ≠ 0 := by
  intro h0
  letI : Fintype (κ →ₐ[ka] k) := Fintype.ofEquiv ι eqv
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv0
  have hw := eq_zero_of_sum_mul_algHom_basis_eq_zero c Finset.univ (fun σ => v (eqv.symm σ)) (fun j => by
    have := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact (Equiv.sum_comp eqv (fun σ => v (eqv.symm σ) * σ (c j))).symm.trans (by simp))
  funext r
  have := hw (eqv r) (Finset.mem_univ _)
  rwa [Equiv.symm_apply_apply] at this

theorem det_oneAddGenericMatrix_eq_prod_algHom [Fintype (κ →ₐ[ka] k)] (hcard : Fintype.card ι = Fintype.card (κ →ₐ[ka] k)) {m : ℕ}
    (u : Fin m → κ) :
    (oneAddGenericMatrix (fun i => (Algebra.leftMulMatrix c (u i)).map (algebraMap ka k))).det =
      ∏ σ : κ →ₐ[ka] k, (1 + ∑ i, MvPolynomial.X i * MvPolynomial.C (σ (u i))) := by
  let eqv : ι ≃ (κ →ₐ[ka] k) := Fintype.equivOfCardEq hcard
  let V : Matrix ι ι k := Matrix.of fun r j => eqv r (c j)
  let f := (MvPolynomial.C : k →+* MvPolynomial (Fin m) k).mapMatrix (m := ι)
  have key : f V * oneAddGenericMatrix (fun i => (Algebra.leftMulMatrix c (u i)).map (algebraMap ka k)) =
      Matrix.diagonal (fun r => 1 + ∑ i, MvPolynomial.X i * MvPolynomial.C (eqv r (u i))) * f V := by
    have h1 : ∀ i, f V * ((Algebra.leftMulMatrix c (u i)).map (algebraMap ka k)).map MvPolynomial.C =
        (Matrix.diagonal (fun r => eqv r (u i))).map MvPolynomial.C * f V := fun i => by
      show f V * f _ = f _ * f V
      rw [← map_mul, ← map_mul, mul_leftMulMatrix_eq_diagonal_mul c eqv (u i)]
    simp only [oneAddGenericMatrix, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum, Matrix.mul_smul, h1]
    rw [show Matrix.diagonal (fun r => 1 + ∑ i, MvPolynomial.X i * MvPolynomial.C (eqv r (u i))) =
        1 + ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) k) • (Matrix.diagonal (fun r => eqv r (u i))).map MvPolynomial.C by
      ext r l
      by_cases h : r = l
      · subst h; simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply, h, Matrix.one_apply_ne h]]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul]
    simp only [Matrix.smul_mul]
  have hd := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at hd
  have hV : (f V).det ≠ 0 := by
    rw [← RingHom.map_det, ne_eq, MvPolynomial.C_eq_zero]; exact det_algHom_basis_matrix_ne_zero c eqv
  have := mul_right_cancel₀ hV hd
  rw [this]
  exact Equiv.prod_comp eqv (fun σ => 1 + ∑ i, MvPolynomial.X i * MvPolynomial.C (σ (u i)))

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
