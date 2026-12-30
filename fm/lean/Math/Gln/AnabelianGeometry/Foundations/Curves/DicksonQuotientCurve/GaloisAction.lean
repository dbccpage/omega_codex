import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.QuotientField

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mem_adjoin_pair_of_adjoin_pair {K Y : Type} [Field K] [Field Y] [Algebra K Y] (p q : Y) :
    ∀ b : IntermediateField.adjoin K ({p, q} : Set Y), b ∈ IntermediateField.adjoin K
      ({⟨p, IntermediateField.subset_adjoin K _ (Or.inl rfl)⟩,
        ⟨q, IntermediateField.subset_adjoin K _ (Or.inr rfl)⟩} :
        Set (IntermediateField.adjoin K ({p, q} : Set Y))) := by
  set S := IntermediateField.adjoin K ({p, q} : Set Y)
  intro b
  have hm := IntermediateField.adjoin_map K
    ({⟨p, IntermediateField.subset_adjoin K _ (Or.inl rfl)⟩,
      ⟨q, IntermediateField.subset_adjoin K _ (Or.inr rfl)⟩} : Set S) S.val
  rw [Set.image_insert_eq, Set.image_singleton] at hm
  have hb : (b : Y) ∈ IntermediateField.adjoin K
      ({S.val ⟨p, IntermediateField.subset_adjoin K _ (Or.inl rfl)⟩,
        S.val ⟨q, IntermediateField.subset_adjoin K _ (Or.inr rfl)⟩} : Set Y) := b.2
  rw [← hm, IntermediateField.mem_map] at hb
  obtain ⟨b', hb', he⟩ := hb
  have : b' = b := Subtype.ext he
  rw [← this]; exact hb'

variable {F : Type} [Field F] [Fintype F] {c d : F} {Y : Type} [Field Y] [Algebra (RatFuncClosure F) Y]
  {z y : Y} {σ : HE.GK (RatFunc F) →* RingAut Y} {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)}
  {io : Y ≃ₐ[RatFuncClosure F] Y}

theorem galois_symm_mem_dicksonQuotientField (hG : IsKloostermanGenericCurve c d z y σ κ io) (g : HE.GK (RatFunc F)) :
    ∀ x ∈ DicksonQuotientField io z y, (σ g).symm x ∈ DicksonQuotientField io z y := by
  intro x hx
  have h := galois_mem_dicksonQuotientField hG g⁻¹ x hx
  rw [map_inv] at h
  exact h

def DicksonQuotientGaloisAction (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    HE.GK (RatFunc F) →* RingAut (DicksonQuotientField io z y) where
  toFun g := RingAutRestrictIntermediate _ (σ g) (galois_mem_dicksonQuotientField hG g) (galois_symm_mem_dicksonQuotientField hG g)
  map_one' := by
    ext x
    show σ 1 x = x
    rw [map_one]; rfl
  map_mul' g h := by
    ext x
    show σ (g * h) x = σ g (σ h x)
    rw [map_mul]; rfl

theorem dicksonQuotientGaloisAction_val (hG : IsKloostermanGenericCurve c d z y σ κ io) (g : HE.GK (RatFunc F))
    (x : DicksonQuotientField io z y) : ((DicksonQuotientGaloisAction hG g x : DicksonQuotientField io z y) : Y) = σ g x := rfl

end G
end PadicSections
