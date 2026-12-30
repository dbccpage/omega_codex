import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.InducedAutomorphism
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.ValuationComap

noncomputable section

namespace PadicSections
namespace G

section Tower

variable {L M : Type} [Field L] [Field M] [Algebra L M] (N : IntermediateField L M)
  (U : Subgroup (M ≃ₐ[L] M))

theorem le_fixedField_of_le_fixingSubgroup (hU : U ≤ N.fixingSubgroup) : N ≤ IntermediateField.fixedField U := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact (IntermediateField.mem_fixingSubgroup_iff N σ).1 (hU hσ) x hx

theorem map_mem_fixedField_of_mem_fixingSubgroup (hn : ∀ h ∈ N.fixingSubgroup, ∀ u ∈ U, h * u * h⁻¹ ∈ U) {σ : M ≃ₐ[L] M}
    (hσ : σ ∈ N.fixingSubgroup) {y : M} (hy : y ∈ IntermediateField.fixedField U) : σ y ∈ IntermediateField.fixedField U := by
  rw [IntermediateField.mem_fixedField_iff] at hy ⊢
  intro u hu
  have h1 : σ⁻¹ * u * σ ∈ U := by simpa using hn σ⁻¹ (inv_mem hσ) u hu
  have e : σ ((σ⁻¹ * u * σ) y) = u (σ y) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ σ⁻¹, mul_inv_cancel,
      AlgEquiv.one_apply]
  rw [← e, hy _ h1]

def restrictToFixedFieldLayer (hU : U ≤ N.fixingSubgroup) (hn : ∀ h ∈ N.fixingSubgroup, ∀ u ∈ U, h * u * h⁻¹ ∈ U)
    (σ : M ≃ₐ[L] M) (hσ : σ ∈ N.fixingSubgroup) :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    (IntermediateField.fixedField U) ≃ₐ[N] (IntermediateField.fixedField U) :=
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  { toFun := fun y => ⟨σ y, map_mem_fixedField_of_mem_fixingSubgroup N U hn hσ y.2⟩
    invFun := fun y => ⟨σ⁻¹ y, map_mem_fixedField_of_mem_fixingSubgroup N U hn (inv_mem hσ) y.2⟩
    left_inv := fun y => Subtype.ext (by
      show (σ⁻¹ * σ) (y : M) = y
      rw [inv_mul_cancel, AlgEquiv.one_apply])
    right_inv := fun y => Subtype.ext (by
      show (σ * σ⁻¹) (y : M) = y
      rw [mul_inv_cancel, AlgEquiv.one_apply])
    map_mul' := fun x y => Subtype.ext (map_mul σ (x : M) (y : M))
    map_add' := fun x y => Subtype.ext (map_add σ (x : M) (y : M))
    commutes' := fun x => Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff N σ).1 hσ x x.2) }

def fixedFieldLayerDecompositionGroup (hn : ∀ h ∈ N.fixingSubgroup, ∀ u ∈ U, h * u * h⁻¹ ∈ U) (W : ValuationSubring M) :
    Subgroup (M ≃ₐ[L] M) where
  carrier := {σ | σ ∈ N.fixingSubgroup ∧ ∀ y ∈ IntermediateField.fixedField U, σ y ∈ W ↔ y ∈ W}
  one_mem' := ⟨one_mem _, fun _ _ => Iff.rfl⟩
  mul_mem' := fun {σ τ} hσ hτ => ⟨mul_mem hσ.1 hτ.1, fun y hy =>
    (hσ.2 (τ y) (map_mem_fixedField_of_mem_fixingSubgroup N U hn hτ.1 hy)).trans (hτ.2 y hy)⟩
  inv_mem' := fun {σ} hσ => ⟨inv_mem hσ.1, fun y hy => by
    have h1 := hσ.2 (σ⁻¹ y) (map_mem_fixedField_of_mem_fixingSubgroup N U hn (inv_mem hσ.1) hy)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h1
    exact h1.symm⟩

end Tower

end G
end PadicSections
