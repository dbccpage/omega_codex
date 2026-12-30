import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.BreakOnComponent
open Matrix

variable {R : Type} [CommRing R] {n : ℕ}

def exteriorPowerMatrix (i : ℕ) (A : Matrix (Fin n) (Fin n) R) : Matrix (Set.powersetCard (Fin n) i) (Set.powersetCard (Fin n) i) R :=
  LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower i) ((Pi.basisFun R (Fin n)).exteriorPower i)
    (exteriorPower.map i (Matrix.toLin' A))

theorem exteriorPowerMatrix_apply (i : ℕ) (A : Matrix (Fin n) (Fin n) R) (s t : Set.powersetCard (Fin n) i) :
    exteriorPowerMatrix i A s t = (A.submatrix (s.val.orderEmbOfFin s.prop) (t.val.orderEmbOfFin t.prop)).det := by
  rw [exteriorPowerMatrix, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose]
  congr 1
  ext a c
  simp [Matrix.toLin'_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, Matrix.mulVec_single]

theorem exteriorPowerMatrix_mul (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) : exteriorPowerMatrix i (A * B) = exteriorPowerMatrix i A * exteriorPowerMatrix i B := by
  simp only [exteriorPowerMatrix, Matrix.toLin'_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

theorem exteriorPowerMatrix_one (i : ℕ) : exteriorPowerMatrix i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [exteriorPowerMatrix, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

def cardSubtypeEquivPowersetCard (n i : ℕ) : {I : Finset (Fin n) // I.card = i} ≃ Set.powersetCard (Fin n) i where
  toFun I := ⟨I.1, I.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem compoundMatrix_eq_exteriorPowerMatrix_submatrix (i : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i A = (exteriorPowerMatrix i A).submatrix (cardSubtypeEquivPowersetCard n i) (cardSubtypeEquivPowersetCard n i) := by
  ext I J
  rw [Matrix.submatrix_apply, exteriorPowerMatrix_apply]
  rfl

theorem lam_eq (i : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.AutomorphyLiftingGlobalData.lam i A = (exteriorPowerMatrix i A).submatrix (((Fintype.equivFin _).symm.trans (cardSubtypeEquivPowersetCard n i))) (((Fintype.equivFin _).symm.trans (cardSubtypeEquivPowersetCard n i))) := by
  rw [ArtinGalois.AutomorphyLiftingGlobalData.lam, compoundMatrix_eq_exteriorPowerMatrix_submatrix, Matrix.submatrix_submatrix]
  rfl

theorem lam_mul (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.AutomorphyLiftingGlobalData.lam i (A * B) = ArtinGalois.AutomorphyLiftingGlobalData.lam i A * ArtinGalois.AutomorphyLiftingGlobalData.lam i B := by
  rw [lam_eq, lam_eq, lam_eq, exteriorPowerMatrix_mul, Matrix.submatrix_mul_equiv]

theorem lam_one (i : ℕ) : ArtinGalois.AutomorphyLiftingGlobalData.lam i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [lam_eq, exteriorPowerMatrix_one, Matrix.submatrix_one_equiv]

end ArtinGaloisProofs.BreakOnComponent
