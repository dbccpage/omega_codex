import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement

noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.TwistedDualRep.Ext
variable {R : Type} [CommRing R] {n : ℕ} (i : ℕ)

def eI : {I : Finset (Fin n) // I.card = i} ≃ ↑(Set.powersetCard (Fin n) i) where
  toFun I := ⟨I.1, I.2⟩
  invFun I := ⟨I.1, I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exteriorPowerMatrix_eq_toMatrix₂ (A : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i A = (LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower i) ((Pi.basisFun R (Fin n)).exteriorPower i)
      (exteriorPower.map i A.mulVecLin)).submatrix (eI i) (eI i) := by
  ext I J
  rw [submatrix_apply, LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [ArtinGalois.Data.exteriorPowerMatrix₂]
  rw [← Matrix.det_transpose]
  congr 1
  ext a b
  simp only [transpose_apply, submatrix_apply, of_apply, Function.comp_apply, Pi.basisFun_apply, mulVecLin_apply,
    mulVec_single_one, Module.Basis.coord_apply, Pi.basisFun_repr, col_apply]
  rfl

theorem isUnit_exteriorPowerMatrix {A : Matrix (Fin n) (Fin n) R} (h : IsUnit A) : IsUnit (ArtinGalois.Data.exteriorPowerMatrix₂ i A) := by
  obtain ⟨A, rfl⟩ := h
  have key : ∀ B C : Matrix (Fin n) (Fin n) R, ArtinGalois.Data.exteriorPowerMatrix₂ i (B * C) = ArtinGalois.Data.exteriorPowerMatrix₂ i B * ArtinGalois.Data.exteriorPowerMatrix₂ i C := fun B C => by
    rw [exteriorPowerMatrix_eq_toMatrix₂, exteriorPowerMatrix_eq_toMatrix₂, exteriorPowerMatrix_eq_toMatrix₂, mulVecLin_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _
      ((Pi.basisFun R (Fin n)).exteriorPower i), submatrix_mul_equiv]
  have one : ArtinGalois.Data.exteriorPowerMatrix₂ i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
    rw [exteriorPowerMatrix_eq_toMatrix₂, mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrix_id, submatrix_one_equiv]
  exact ⟨⟨ArtinGalois.Data.exteriorPowerMatrix₂ i A.val, ArtinGalois.Data.exteriorPowerMatrix₂ i A⁻¹.val, by rw [← key, A.mul_inv, one], by rw [← key, A.inv_mul, one]⟩, rfl⟩

end ArtinAllFieldsProofs.TwistedDualRep.Ext
