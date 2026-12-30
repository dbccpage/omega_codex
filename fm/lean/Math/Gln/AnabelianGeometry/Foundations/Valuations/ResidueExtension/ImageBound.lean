import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionAction

noncomputable section

namespace PadicSections
namespace G

section Count2

variable {L M : Type} [Field L] [Field M] [Algebra L M] (N : IntermediateField L M)
  (U : Subgroup (M ≃ₐ[L] M)) (hU : U ≤ N.fixingSubgroup)
  (hn : ∀ h ∈ N.fixingSubgroup, ∀ u ∈ U, h * u * h⁻¹ ∈ U) (W : ValuationSubring M)

include hn in
theorem card_image_stabilizing_subgroup_le
    (hIn : ∀ σ ∈ N.fixingSubgroup, (∀ y ∈ IntermediateField.fixedField U, σ y ∈ W ↔ y ∈ W) →
      (∀ y ∈ IntermediateField.fixedField U, y ∈ W → W.valuation (σ y - y) < 1) → σ ∈ U)
    (X : Subgroup (M ≃ₐ[L] M)) (hX : ∀ σ ∈ X, σ ∈ N.fixingSubgroup ∧ ∀ y, σ y ∈ W ↔ y ∈ W) :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    letI := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
    Finite (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) →
    U.relIndex (X ⊔ U) ≤ Nat.card (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := by
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  letI := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
  intro hfin
  have hXZ : X ⊔ U ≤ fixedFieldLayerDecompositionGroup N U hn W :=
    sup_le (fun σ hσ => ⟨(hX σ hσ).1, fun y _ => (hX σ hσ).2 y⟩)
      (fun u hu => ⟨hU hu, fun y hy => by
        rw [(IntermediateField.mem_fixedField_iff _ _).1 hy u hu]⟩)
  have hker := residueExtensionAction_ker_le N U hU hn W hIn
  have hcard : U.relIndex (fixedFieldLayerDecompositionGroup N U hn W) = Nat.card (residueExtensionAction N U hU hn W).range := by
    rw [Subgroup.relIndex, ← hker, Subgroup.index_ker]
  have hle : U.relIndex (fixedFieldLayerDecompositionGroup N U hn W) ≤ Nat.card (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := by
    rw [hcard]
    exact Subgroup.card_le_card_group _
  have hne : U.relIndex (fixedFieldLayerDecompositionGroup N U hn W) ≠ 0 := by
    rw [hcard]
    exact Nat.card_pos.ne'
  have hmul := Subgroup.relIndex_mul_relIndex U (X ⊔ U) _ le_sup_right hXZ
  have hne2 : (X ⊔ U).relIndex (fixedFieldLayerDecompositionGroup N U hn W) ≠ 0 := fun h => hne (by rw [← hmul, h, mul_zero])
  calc U.relIndex (X ⊔ U) ≤ U.relIndex (X ⊔ U) * (X ⊔ U).relIndex (fixedFieldLayerDecompositionGroup N U hn W) :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne2)
    _ = U.relIndex (fixedFieldLayerDecompositionGroup N U hn W) := hmul
    _ ≤ _ := hle

end Count2

end G
end PadicSections
