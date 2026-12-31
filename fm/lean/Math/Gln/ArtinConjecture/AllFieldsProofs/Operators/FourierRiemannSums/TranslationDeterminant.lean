import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.Estimates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical
open Matrix NumberField
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
open ArtinAllFields ArtinAllFields.EF.Op ArtinAllFields.Ch ArtinAllFields.Cx
variable {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] {N : ℕ}

def xiEquiv : (Dir K N N → ℚ) ≃ₗ[ℚ] SquareMatrix₁₃ N K where
  toFun := xi
  invFun X d := (integralBasis K).repr (X d.1 d.2.1) d.2.2
  map_add' q q' := by simp only [xi, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r q := by simp only [xi, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
  left_inv q := funext fun d => repr_xi q d.1 d.2.1 d.2.2
  right_inv X := by
    refine Matrix.ext fun a b => ?_
    rw [xi_apply]
    exact (integralBasis K).sum_repr (X a b)

def conjMap (g h : SquareMatrix₁₃ N K) : SquareMatrix₁₃ N K →ₗ[K] SquareMatrix₁₃ N K where
  toFun X := g * X * h
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def rowMap (h : SquareMatrix₁₃ N K) : (Fin N → Fin N → K) →ₗ[K] (Fin N → Fin N → K) :=
  LinearMap.pi fun a => Matrix.vecMulLinear h ∘ₗ LinearMap.proj a

theorem det_rowMap (h : SquareMatrix₁₃ N K) : LinearMap.det (rowMap h) = h.det ^ N := by
  rw [rowMap, LinearMap.det_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have : Matrix.vecMulLinear h = Matrix.toLin' hᵀ := by
    ext v b; simp [Matrix.vecMulLinear, Matrix.mulVec_transpose]
  rw [this, LinearMap.det_toLin', det_transpose]

theorem conjMap_one_right (h : SquareMatrix₁₃ N K) : (conjMap 1 h : (Fin N → Fin N → K) →ₗ[K] (Fin N → Fin N → K)) = rowMap h := by
  refine LinearMap.ext fun X => funext fun a => funext fun b => ?_
  show (1 * X * h) a b = ((rowMap h) X) a b
  simp only [rowMap, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval,
    Matrix.vecMulLinear_apply, Matrix.one_mul]
  rfl

theorem det_conjMap (g h : SquareMatrix₁₃ N K) : LinearMap.det (conjMap g h) = g.det ^ N * h.det ^ N := by
  have e1 : conjMap g h = conjMap g 1 ∘ₗ conjMap 1 h := by
    refine LinearMap.ext fun X => ?_
    show g * X * h = g * (1 * X * h) * 1
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have e2 : conjMap g (1 : SquareMatrix₁₃ N K) = (Matrix.transposeLinearEquiv (Fin N) (Fin N) K K).symm.toLinearMap ∘ₗ
      conjMap 1 gᵀ ∘ₗ (Matrix.transposeLinearEquiv (Fin N) (Fin N) K K).toLinearMap := by
    refine LinearMap.ext fun X => ?_
    show g * X * 1 = (1 * Xᵀ * gᵀ)ᵀ
    rw [Matrix.mul_one, Matrix.one_mul, ← Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [e1, LinearMap.det_comp, e2]
  rw [show (Matrix.transposeLinearEquiv (Fin N) (Fin N) K K).symm.toLinearMap ∘ₗ conjMap 1 gᵀ ∘ₗ
      (Matrix.transposeLinearEquiv (Fin N) (Fin N) K K).toLinearMap =
      (Matrix.transposeLinearEquiv (Fin N) (Fin N) K K).symm.toLinearMap ∘ₗ conjMap 1 gᵀ ∘ₗ
      (Matrix.transposeLinearEquiv (Fin N) (Fin N) K K).symm.symm.toLinearMap from rfl, LinearMap.det_conj]
  have h1 : LinearMap.det (conjMap 1 gᵀ) = g.det ^ N := by
    have := det_rowMap gᵀ
    rw [det_transpose] at this
    rw [← this, ← conjMap_one_right]; rfl
  have h2 : LinearMap.det (conjMap 1 h) = h.det ^ N := by
    rw [← det_rowMap h, ← conjMap_one_right]; rfl
  rw [h1, h2]

def twoSidedMulCoordinateMatrix (g h : SquareMatrix₁₃ N K) : Matrix (Dir K N N) (Dir K N N) ℚ :=
  LinearMap.toMatrix' (xiEquiv.symm.toLinearMap ∘ₗ (conjMap g h).restrictScalars ℚ ∘ₗ xiEquiv.toLinearMap)

theorem xi_bmat_mulVec (g h : SquareMatrix₁₃ N K) (q : Dir K N N → ℚ) : xi (twoSidedMulCoordinateMatrix g h *ᵥ q) = g * xi q * h := by
  rw [twoSidedMulCoordinateMatrix, LinearMap.toMatrix'_mulVec]
  show xiEquiv (xiEquiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]; rfl

theorem det_twoSidedMulCoordinateMatrix (g h : SquareMatrix₁₃ N K) : (twoSidedMulCoordinateMatrix g h).det = Algebra.norm ℚ (g.det ^ N * h.det ^ N) := by
  rw [twoSidedMulCoordinateMatrix, LinearMap.det_toMatrix']
  rw [show xiEquiv.symm.toLinearMap ∘ₗ (conjMap g h).restrictScalars ℚ ∘ₗ xiEquiv.toLinearMap =
      xiEquiv.symm.toLinearMap ∘ₗ (conjMap g h).restrictScalars ℚ ∘ₗ xiEquiv.symm.symm.toLinearMap from rfl, LinearMap.det_conj,
    LinearMap.det_restrictScalars, det_conjMap]

end ArtinAllFieldsProofs.AdelicMatrixGridSums
