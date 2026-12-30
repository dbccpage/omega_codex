import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Layer

noncomputable section

namespace PadicSections
namespace G

section Count

variable {L M : Type} [Field L] [Field M] [Algebra L M] (N : IntermediateField L M)
  (U : Subgroup (M ≃ₐ[L] M)) (hU : U ≤ N.fixingSubgroup)
  (hn : ∀ h ∈ N.fixingSubgroup, ∀ u ∈ U, h * u * h⁻¹ ∈ U) (W : ValuationSubring M)

def residueExtensionAction :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    letI := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
    fixedFieldLayerDecompositionGroup N U hn W →* (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra;
  letI := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra;
  { toFun := fun σ => residueAutOfStable (W.comap (IntermediateField.fixedField U).val.toRingHom) (restrictToFixedFieldLayer N U hU hn σ σ.2.1) (fun y => σ.2.2 y y.2)
    map_one' := by
      refine (residueAutOfStable_eq_one_iff _ _ _).2 (fun a _ => ?_)
      have e : restrictToFixedFieldLayer N U hU hn (1 : fixedFieldLayerDecompositionGroup N U hn W) (1 : fixedFieldLayerDecompositionGroup N U hn W).2.1 a = a :=
        Subtype.ext rfl
      rw [e, sub_self, map_zero]
      exact zero_lt_one
    map_mul' := fun σ τ => by
      refine AlgEquiv.ext fun x => ?_
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      rfl }

theorem residueExtensionAction_ker_le
    (hIn : ∀ σ ∈ N.fixingSubgroup, (∀ y ∈ IntermediateField.fixedField U, σ y ∈ W ↔ y ∈ W) →
      (∀ y ∈ IntermediateField.fixedField U, y ∈ W → W.valuation (σ y - y) < 1) → σ ∈ U) :
    (residueExtensionAction N U hU hn W).ker = U.subgroupOf (fixedFieldLayerDecompositionGroup N U hn W) := by
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  letI := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    refine hIn σ σ.2.1 σ.2.2 (fun y hy hyW => ?_)
    have h' : residueAutOfStable (W.comap (IntermediateField.fixedField U).val.toRingHom) (restrictToFixedFieldLayer N U hU hn σ σ.2.1) (fun y => σ.2.2 y y.2) = 1 := h
    have h1 := (residueAutOfStable_eq_one_iff _ _ _).1 h' ⟨y, hy⟩ hyW
    rw [ValuationComapStrict.comap_lt_one] at h1
    exact h1
  · intro hu
    show residueAutOfStable (W.comap (IntermediateField.fixedField U).val.toRingHom) (restrictToFixedFieldLayer N U hU hn σ σ.2.1) (fun y => σ.2.2 y y.2) = 1
    refine (residueAutOfStable_eq_one_iff _ _ _).2 (fun a _ => ?_)
    have e : restrictToFixedFieldLayer N U hU hn σ σ.2.1 a = a :=
      Subtype.ext ((IntermediateField.mem_fixedField_iff _ _).1 a.2 σ hu)
    rw [e, sub_self, map_zero]
    exact zero_lt_one

end Count

end G
end PadicSections
