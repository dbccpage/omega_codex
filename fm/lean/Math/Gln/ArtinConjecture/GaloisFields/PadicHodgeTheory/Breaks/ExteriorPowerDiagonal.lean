import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.ProductCharacter

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.b1_b11
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem exteriorPowerMatrix_diagonal₂ {n : ℕ} (i : ℕ) {R : Type} [CommRing R] (d : Fin n → R) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i (Matrix.diagonal d) = Matrix.diagonal fun I : {I : Finset (Fin n) // I.card = i} =>
      ∏ a ∈ I.1, d a := by
  ext I J
  unfold ArtinGalois.Data.exteriorPowerMatrix₂
  by_cases h : I = J
  · subst h
    rw [Matrix.submatrix_diagonal _ _ (I.1.orderEmbOfFin I.2).injective, Matrix.det_diagonal,
      Matrix.diagonal_apply_eq]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ I.1 I.2]
    rw [Finset.prod_map]; rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    have : ¬ I.1 ⊆ J.1 := fun hs => h (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [I.2, J.2])))
    obtain ⟨a, haI, haJ⟩ := Finset.not_subset.1 this
    have hr : a ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact haI
    obtain ⟨k, hk⟩ := hr
    refine Matrix.det_eq_zero_of_row_eq_zero k fun l => ?_
    rw [Matrix.submatrix_apply, hk, Matrix.diagonal_apply_ne]
    intro e; exact haJ (e ▸ Finset.orderEmbOfFin_mem J.1 J.2 l)

open Classical in
theorem twistedExteriorPower_eq_diagonal {n : ℕ} (κ i : ℕ) (U : LRep p n) (u : Fin n → Γ p → (Qp p)ˣ) (g : Γ p)
    (hU : (U g).val = Matrix.diagonal fun a => (u a g : Qp p)) :
    ArtinGalois.Data.TwistedExteriorPower κ i U g = dgL (fun k => psi (κ * i * (n - i) / 2) u ((Fintype.equivFin _).symm k).1) g := by
  have hM : ((DworkFamily.St.localCyclotomicCharacter g : Qp p) ^ (κ * i * (n - i) / 2)) • (ArtinGalois.Data.exteriorPowerMatrix₂ i (U g).val).submatrix
      (Fintype.equivFin {I : Finset (Fin n) // I.card = i}).symm (Fintype.equivFin _).symm =
      (dgL (fun k => psi (κ * i * (n - i) / 2) u ((Fintype.equivFin _).symm k).1) g).val := by
    rw [show (DworkFamily.St.localCyclotomicCharacter g : Qp p) = (epsL g : Qp p) from rfl, hU, exteriorPowerMatrix_diagonal₂, Matrix.submatrix_diagonal_equiv]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [dgL, psi]
    · simp [dgL, Matrix.diagonal_apply_ne _ hab]
  unfold ArtinGalois.Data.TwistedExteriorPower
  simp only
  rw [hM, dif_pos (Units.isUnit _)]
  exact Units.ext (IsUnit.unit_spec _)
end ArtinGaloisProofs.b1_b11
