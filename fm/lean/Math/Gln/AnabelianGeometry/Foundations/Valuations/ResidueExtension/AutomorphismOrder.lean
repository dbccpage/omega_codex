import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Layer

noncomputable section

namespace PadicSections
namespace G

def FixedFieldAutOrderDvdPrime : Prop := ∀ (L M : Type) [Field L] [Field M] [Algebra L M] [IsGalois L M]
  (N : IntermediateField L M) (U : Subgroup (M ≃ₐ[L] M)) (hU : U ≤ N.fixingSubgroup) (l : ℕ),
  (∀ h ∈ N.fixingSubgroup, ∀ u ∈ U, h * u * h⁻¹ ∈ U) → (∀ a ∈ N.fixingSubgroup, a ^ l ∈ U) →
  letI : Algebra N (IntermediateField.fixedField U) :=
    (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  ∀ τ : IntermediateField.fixedField U ≃ₐ[N] IntermediateField.fixedField U, τ ^ l = 1

theorem fixedFieldAutOrderDvdPrime_holds : FixedFieldAutOrderDvdPrime := by
  intro L M _ _ _ _ N U hU l _ hpow
  let _ : Algebra N (IntermediateField.fixedField U) :=
    (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  intro τ
  have : IsScalarTower N (IntermediateField.fixedField U) M :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsGalois N M := IsGalois.tower_top_of_isGalois L N M
  set σ : M ≃ₐ[N] M := τ.liftNormal M with hσ
  have hcomm : ∀ (k : ℕ) (x : IntermediateField.fixedField U),
      (σ ^ k) (algebraMap (IntermediateField.fixedField U) M x) =
        algebraMap (IntermediateField.fixedField U) M ((τ ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.liftNormal_commutes, ih]
  set τ' : M ≃ₐ[L] M := σ.restrictScalars L with hτ'
  have hτ'N : τ' ∈ N.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩
  have hU' := hpow τ' hτ'N
  ext x
  have h1 : ((τ' ^ l) (algebraMap (IntermediateField.fixedField U) M x)) =
      algebraMap (IntermediateField.fixedField U) M x :=
    (IntermediateField.mem_fixedField_iff _ _).1 x.2 _ hU'
  have h2 : (τ' ^ l) (algebraMap (IntermediateField.fixedField U) M x) =
      (σ ^ l) (algebraMap (IntermediateField.fixedField U) M x) := by
    have hgen : ∀ (k : ℕ) (y : M), (τ' ^ k) y = (σ ^ k) y := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih => intro y; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
    exact hgen l _
  show algebraMap (IntermediateField.fixedField U) M ((τ ^ l) x) =
    algebraMap (IntermediateField.fixedField U) M x
  rw [← hcomm, ← h2, h1]

end G
end PadicSections
