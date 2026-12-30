import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.GaussThetaIntegralCoordinateChange
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinAllFieldsLemmas.GaussThetaIntegralPushforward

variable {J : Type} [Fintype J] [DecidableEq J]

theorem mulVec_congr (A : Matrix J J ℂ) (H : Matrix J J ℂ) (l : J → ℂ) :
    (Aᵀ * H * A.map star) *ᵥ star l = (H *ᵥ star (A *ᵥ l)) ᵥ* A := by
  have h : (A.map star) *ᵥ star l = star (A *ᵥ l) := by
    rw [Matrix.star_mulVec]
    funext j
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_transpose]

theorem gaussAt_push (A : GL J ℂ) (H : J → Matrix J J ℂ) (α : ArtinSoluble.Z.K.Frac J) (t : J → ℝ) :
    ArtinSoluble.Z.K.gaussAt (fun i => A.valᵀ * H i * A.val.map star) (ArtinSoluble.Z.K.push A⁻¹ α) t
      = ArtinSoluble.Z.K.gaussAt H α t := by
  classical
  unfold ArtinSoluble.Z.K.gaussAt
  have hA : A.val * (A⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hA' : (A⁻¹).val * A.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let e : (J → ℂ) ≃ (J → ℂ) :=
    { toFun := fun l => A.val *ᵥ l
      invFun := fun l => (A⁻¹).val *ᵥ l
      left_inv := fun l => by simp only [Matrix.mulVec_mulVec, hA', Matrix.one_mulVec]
      right_inv := fun l => by simp only [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] }
  have hS : (∑ i, (t i : ℂ) • (A.valᵀ * H i * A.val.map star))
      = A.valᵀ * (∑ i, (t i : ℂ) • H i) * A.val.map star := by
    simp [Matrix.mul_sum, Matrix.sum_mul]
  rw [hS]
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro l
  have hd : (Matrix.of fun i => (A.valᵀ * H i * A.val.map star) *ᵥ star l).det
      = (Matrix.of fun i => H i *ᵥ star (A.val *ᵥ l)).det * A.val.det := by
    rw [← Matrix.det_mul]
    congr 1
    ext i j
    rw [Matrix.of_apply, mulVec_congr]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have he : e l = A.val *ᵥ l := rfl
  rw [hd, he]
  simp only [ArtinSoluble.Z.K.push, LinearMap.coe_mk, AddHom.coe_mk, inv_inv, ArtinSoluble.Z.K.herm]
  rw [mulVec_congr, Matrix.vecMul_vecMul, hA, Matrix.vecMul_one,
    dotProduct_comm l, ← Matrix.dotProduct_mulVec, dotProduct_comm _ (A.val *ᵥ l)]
  have hdet : (A⁻¹).val.det * A.val.det = 1 := by rw [← Matrix.det_mul, hA', Matrix.det_one]
  linear_combination
    (α (A.val *ᵥ l) ((∑ i, (t i : ℂ) • H i) *ᵥ star (A.val *ᵥ l)) *
      Complex.exp (-((A.val *ᵥ l) ⬝ᵥ ((∑ i, (t i : ℂ) • H i) *ᵥ star (A.val *ᵥ l)))) *
      (Matrix.of fun i => H i *ᵥ star (A.val *ᵥ l)).det) * hdet

end ArtinAllFieldsLemmas.GaussThetaIntegralPushforward

theorem ArtinAllFieldsProofs.Z.X.headGaussPush_holds : ArtinAllFieldsProofs.Z.X.HeadGaussPush := by
  unfold ArtinAllFieldsProofs.Z.X.HeadGaussPush
  intro J _ _ A H α
  unfold ArtinSoluble.Z.K.gauss
  simp only [ArtinAllFieldsLemmas.GaussThetaIntegralPushforward.gaussAt_push]
