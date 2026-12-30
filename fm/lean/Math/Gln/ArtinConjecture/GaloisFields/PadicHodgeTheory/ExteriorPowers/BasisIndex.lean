import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
set_option autoImplicit false
open Matrix

noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
variable {R : Type} [CommRing R] {n : ℕ}

def eI (n i : ℕ) : {I : Finset (Fin n) // I.card = i} ≃ ↑(Set.powersetCard (Fin n) i) :=
  Equiv.subtypeEquivRight fun _ => Iff.rfl

theorem ofFinEmbEquiv_symm_eq_orderEmbOfFin (i : ℕ) (I : {I : Finset (Fin n) // I.card = i}) :
    Set.powersetCard.ofFinEmbEquiv.symm (eI n i I) = I.1.orderEmbOfFin I.2 := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; rfl

theorem exteriorPowerMatrix_eq_toMatrix (i : ℕ) (A : Matrix (Fin n) (Fin n) R) (I J : {I : Finset (Fin n) // I.card = i}) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i A I J = LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower i)
      ((Pi.basisFun R (Fin n)).exteriorPower i) (exteriorPower.map i (Matrix.toLin' A)) (eI n i I) (eI n i J) := by
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [ArtinGalois.Data.exteriorPowerMatrix₂, ← Matrix.det_transpose]
  congr 1
  ext k l
  simp [ofFinEmbEquiv_symm_eq_orderEmbOfFin, Matrix.toLin'_apply]

theorem exteriorPowerMatrix_mul₃ (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i (A * B) = ArtinGalois.Data.exteriorPowerMatrix₂ i A * ArtinGalois.Data.exteriorPowerMatrix₂ i B := by
  classical
  have key : ∀ A : Matrix (Fin n) (Fin n) R, ArtinGalois.Data.exteriorPowerMatrix₂ i A =
      (LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower i) ((Pi.basisFun R (Fin n)).exteriorPower i)
        (exteriorPower.map i (Matrix.toLin' A))).submatrix (eI n i) (eI n i) := fun A => by
    ext I J; exact exteriorPowerMatrix_eq_toMatrix i A I J
  rw [key, key, key, Matrix.toLin'_mul, exteriorPower.map_comp,
    LinearMap.toMatrix_comp _ ((Pi.basisFun R (Fin n)).exteriorPower i), Matrix.submatrix_mul_equiv]

theorem exteriorPowerMatrix_one₃ (i : ℕ) : ArtinGalois.Data.exteriorPowerMatrix₂ i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext I J
  rw [exteriorPowerMatrix_eq_toMatrix, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id, Matrix.one_apply,
    Matrix.one_apply]
  exact if_congr (eI n i).injective.eq_iff rfl rfl

theorem exteriorPowerMatrix_map {S : Type} [CommRing S] (f : R →+* S) (i : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (ArtinGalois.Data.exteriorPowerMatrix₂ i A).map f = ArtinGalois.Data.exteriorPowerMatrix₂ i (A.map f) := by
  ext I J
  simp only [Matrix.map_apply, ArtinGalois.Data.exteriorPowerMatrix₂]
  rw [RingHom.map_det]
  rfl

theorem exteriorPowerMatrix_diagonal (i : ℕ) (d : Fin n → R) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i (Matrix.diagonal d) = Matrix.diagonal fun I => ∏ l ∈ I.1, d l := by
  ext I J
  by_cases h : I = J
  · subst h
    rw [Matrix.diagonal_apply_eq, ArtinGalois.Data.exteriorPowerMatrix₂]
    change (Matrix.submatrix (Matrix.diagonal d) (I.1.orderEmbOfFin I.2).toEmbedding
      (I.1.orderEmbOfFin I.2).toEmbedding).det = _
    rw [Matrix.submatrix_diagonal_embedding, Matrix.det_diagonal]
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ I.1 I.2]
    rw [Finset.prod_image fun x _ y _ e => (I.1.orderEmbOfFin I.2).injective e]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h, ArtinGalois.Data.exteriorPowerMatrix₂]
    obtain ⟨l, hlJ, hlI⟩ : ∃ l ∈ J.1, l ∉ I.1 := by
      by_contra hc
      push Not at hc
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [I.2, J.2])).symm)
    obtain ⟨k, hk⟩ : ∃ k, J.1.orderEmbOfFin J.2 k = l := by
      rw [← Finset.image_orderEmbOfFin_univ J.1 J.2] at hlJ
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hlJ
      exact ⟨k, hk⟩
    refine Matrix.det_eq_zero_of_column_eq_zero k fun j => ?_
    rw [Matrix.submatrix_apply, hk, Matrix.diagonal_apply_ne]
    rintro e
    exact hlI (e ▸ Finset.orderEmbOfFin_mem I.1 I.2 j)

end ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
