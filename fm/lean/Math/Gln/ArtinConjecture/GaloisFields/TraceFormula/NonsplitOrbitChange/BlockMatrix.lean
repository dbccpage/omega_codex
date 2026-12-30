import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.ChangeOfCoordinates
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.Stabiliser
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

section blocks
variable {K : Type} [CommRing K]

def eB (n r : ℕ) (h : r ≤ n) : Fin n ≃ Fin r ⊕ Fin (n - r) :=
  (finCongr (by omega : n = r + (n - r))).trans finSumFinEquiv.symm

theorem eB_eq_inl_of_lt {n r : ℕ} (h : r ≤ n) (i : Fin n) (hi : i.val < r) : eB n r h i = Sum.inl ⟨i.val, hi⟩ := by
  have e1 : finCongr (by omega : n = r + (n - r)) i = Fin.castAdd (n - r) ⟨i.val, hi⟩ := Fin.ext rfl
  simp only [eB, Equiv.trans_apply, e1, finSumFinEquiv_symm_apply_castAdd]

theorem eB_eq_inr_of_le {n r : ℕ} (h : r ≤ n) (i : Fin n) (hi : r ≤ i.val) :
    eB n r h i = Sum.inr ⟨i.val - r, by omega⟩ := by
  have e1 : finCongr (by omega : n = r + (n - r)) i = Fin.natAdd r ⟨i.val - r, by omega⟩ :=
    Fin.ext (by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)
  simp only [eB, Equiv.trans_apply, e1, finSumFinEquiv_symm_apply_natAdd]

def bl {n r : ℕ} (h : r ≤ n) (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) : Matrix (Fin n) (Fin n) K :=
  (fromBlocks A B C D).submatrix (eB n r h) (eB n r h)

variable {n r : ℕ} (h : r ≤ n)

theorem blockMatrix_mul₇ (A A' : Matrix (Fin r) (Fin r) K) (B B' : Matrix (Fin r) (Fin (n - r)) K)
    (C C' : Matrix (Fin (n - r)) (Fin r) K) (D D' : Matrix (Fin (n - r)) (Fin (n - r)) K) :
    bl h A B C D * bl h A' B' C' D' = bl h (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  unfold bl; rw [Matrix.submatrix_mul_equiv, fromBlocks_multiply]

theorem blockMatrix_one₆ : bl h (1 : Matrix (Fin r) (Fin r) K) 0 0 1 = 1 := by
  unfold bl; rw [fromBlocks_one, Matrix.submatrix_one_equiv]

theorem blockMatrix_add₂ (A A' : Matrix (Fin r) (Fin r) K) (B B' : Matrix (Fin r) (Fin (n - r)) K)
    (C C' : Matrix (Fin (n - r)) (Fin r) K) (D D' : Matrix (Fin (n - r)) (Fin (n - r)) K) :
    bl h A B C D + bl h A' B' C' D' = bl h (A + A') (B + B') (C + C') (D + D') := by
  unfold bl; rw [← fromBlocks_add]; rfl

theorem blockMatrix_sub₂ (A A' : Matrix (Fin r) (Fin r) K) (B B' : Matrix (Fin r) (Fin (n - r)) K)
    (C C' : Matrix (Fin (n - r)) (Fin r) K) (D D' : Matrix (Fin (n - r)) (Fin (n - r)) K) :
    bl h A B C D - bl h A' B' C' D' = bl h (A - A') (B - B') (C - C') (D - D') := by
  unfold bl; ext i c; simp only [submatrix_apply, Matrix.sub_apply]
  cases eB n r h i <;> cases eB n r h c <;> rfl

theorem blockMatrix_smul₂ (c : K) (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) :
    c • bl h A B C D = bl h (c • A) (c • B) (c • C) (c • D) := by
  unfold bl; rw [← fromBlocks_smul]; rfl

theorem blockMatrix_map₂ {K' : Type} [CommRing K'] (f : K → K') (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) :
    (bl h A B C D).map f = bl h (A.map f) (B.map f) (C.map f) (D.map f) := by
  unfold bl; rw [← fromBlocks_map]; rfl

theorem det_blockMatrix_one_zero (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) :
    (bl h (1 : Matrix (Fin r) (Fin r) K) 0 C D).det = D.det := by
  unfold bl; rw [Matrix.det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, one_mul]

theorem bl_apply_upper_left (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) (i c : Fin n)
    (hi : i.val < r) (hc : c.val < r) : bl h A B C D i c = A ⟨i.val, hi⟩ ⟨c.val, hc⟩ := by
  simp only [bl, submatrix_apply, eB_eq_inl_of_lt h i hi, eB_eq_inl_of_lt h c hc, fromBlocks_apply₁₁]

theorem bl_apply_upper_right (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) (i c : Fin n)
    (hi : i.val < r) (hc : r ≤ c.val) : bl h A B C D i c = B ⟨i.val, hi⟩ ⟨c.val - r, by omega⟩ := by
  simp only [bl, submatrix_apply, eB_eq_inl_of_lt h i hi, eB_eq_inr_of_le h c hc, fromBlocks_apply₁₂]

theorem bl_apply_lower_left (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) (i c : Fin n)
    (hi : r ≤ i.val) (hc : c.val < r) : bl h A B C D i c = C ⟨i.val - r, by omega⟩ ⟨c.val, hc⟩ := by
  simp only [bl, submatrix_apply, eB_eq_inr_of_le h i hi, eB_eq_inl_of_lt h c hc, fromBlocks_apply₂₁]

theorem bl_apply_lower_right (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin (n - r)) K)
    (C : Matrix (Fin (n - r)) (Fin r) K) (D : Matrix (Fin (n - r)) (Fin (n - r)) K) (i c : Fin n)
    (hi : r ≤ i.val) (hc : r ≤ c.val) : bl h A B C D i c = D ⟨i.val - r, by omega⟩ ⟨c.val - r, by omega⟩ := by
  simp only [bl, submatrix_apply, eB_eq_inr_of_le h i hi, eB_eq_inr_of_le h c hc, fromBlocks_apply₂₂]

end blocks
end ArtinGaloisProofs.ThetaBlockAlgebra
