import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.BasisIndex
set_option autoImplicit false
open Matrix

noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
variable {R : Type} [CommRing R] {n : ℕ}

abbrev eF (n i : ℕ) : Fin (Fintype.card {I : Finset (Fin n) // I.card = i}) ≃ {I : Finset (Fin n) // I.card = i} :=
  (Fintype.equivFin _).symm

theorem lam_eq (i : ℕ) (A : Matrix (Fin n) (Fin n) R) : ArtinGalois.AutomorphyLiftingGlobalData.lam i A = (ArtinGalois.Data.exteriorPowerMatrix₂ i A).submatrix (eF n i) (eF n i) :=
  rfl

theorem lam_mul (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) : ArtinGalois.AutomorphyLiftingGlobalData.lam i (A * B) = ArtinGalois.AutomorphyLiftingGlobalData.lam i A * ArtinGalois.AutomorphyLiftingGlobalData.lam i B := by
  rw [lam_eq, lam_eq, lam_eq, exteriorPowerMatrix_mul₃, Matrix.submatrix_mul_equiv]

theorem lam_one (i : ℕ) : ArtinGalois.AutomorphyLiftingGlobalData.lam i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [lam_eq, exteriorPowerMatrix_one₃, Matrix.submatrix_one_equiv]

theorem lam_map {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (i : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : (ArtinGalois.AutomorphyLiftingGlobalData.lam i A).map f = ArtinGalois.AutomorphyLiftingGlobalData.lam i (A.map f) := by
  rw [lam_eq, lam_eq, ← Matrix.submatrix_map]
  exact congrArg (fun M => Matrix.submatrix M (eF n i) (eF n i)) (exteriorPowerMatrix_map (f : R →+* S) i A)

theorem lam_diag (i : ℕ) (d : Fin n → R) :
    ArtinGalois.AutomorphyLiftingGlobalData.lam i (Matrix.diagonal d) = Matrix.diagonal fun k => ∏ l ∈ (eF n i k).1, d l := by
  rw [lam_eq, exteriorPowerMatrix_diagonal, Matrix.submatrix_diagonal_equiv]
  rfl

theorem lam_unit (i : ℕ) (A : GL (Fin n) R) : IsUnit (ArtinGalois.AutomorphyLiftingGlobalData.lam i A.val) :=
  have h : ArtinGalois.AutomorphyLiftingGlobalData.lam i A.val * ArtinGalois.AutomorphyLiftingGlobalData.lam i A⁻¹.val = 1 := by rw [← lam_mul, A.mul_inv, lam_one]
  ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, rfl⟩

theorem lam_cont {K : Type} [NormedField K] (i : ℕ) : Continuous fun A : Matrix (Fin n) (Fin n) K => ArtinGalois.AutomorphyLiftingGlobalData.lam i A := by
  refine continuous_pi fun k => continuous_pi fun l => ?_
  change Continuous fun A : Matrix (Fin n) (Fin n) K => (A.submatrix _ _).det
  exact (continuous_id.matrix_submatrix _ _).matrix_det

end ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
