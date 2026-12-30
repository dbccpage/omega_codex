import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.FiniteGalois
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionSurjective

noncomputable section

namespace PadicSections
namespace G

section Ab

variable {L M : Type} [Field L] [Field M] [Algebra L M] [IsGalois L M] (N : IntermediateField L M)
  (U : Subgroup (M ≃ₐ[L] M)) (hU : U ≤ N.fixingSubgroup)

theorem fixedField_exists_lift_algEquiv :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    ∀ τ : (IntermediateField.fixedField U) ≃ₐ[N] (IntermediateField.fixedField U), ∃ σ ∈ N.fixingSubgroup, ∀ y : (IntermediateField.fixedField U), σ (y : M) = (τ y : M) := by
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  intro τ
  haveI : IsScalarTower N (IntermediateField.fixedField U) M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Normal N M := Normal.tower_top_of_normal L N M
  refine ⟨(τ.liftNormal M).restrictScalars L, ?_, fun y => AlgEquiv.liftNormal_commutes τ M y⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (τ.liftNormal M).commutes ⟨x, hx⟩

variable (l : ℕ) (hpow : ∀ a ∈ N.fixingSubgroup, a ^ l ∈ U)
  (hcomm : ∀ a ∈ N.fixingSubgroup, ∀ b ∈ N.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ U)

include hcomm in
theorem fixedField_algEquiv_mul_comm :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    ∀ τ₁ τ₂ : (IntermediateField.fixedField U) ≃ₐ[N] (IntermediateField.fixedField U), τ₁ * τ₂ = τ₂ * τ₁ := by
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  intro τ₁ τ₂
  obtain ⟨σ₁, h₁, e₁⟩ := fixedField_exists_lift_algEquiv N U hU τ₁
  obtain ⟨σ₂, h₂, e₂⟩ := fixedField_exists_lift_algEquiv N U hU τ₂
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  show ((τ₁ (τ₂ y) : IntermediateField.fixedField U) : M) = ((τ₂ (τ₁ y) : IntermediateField.fixedField U) : M)
  rw [← e₁, ← e₂, ← e₂, ← e₁]
  have hc : σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹ ∈ U := hcomm _ h₁ _ h₂
  have hy : σ₂ (σ₁ (y : M)) ∈ IntermediateField.fixedField U := by rw [e₁, e₂]; exact (τ₂ (τ₁ y)).2
  have hf := (IntermediateField.mem_fixedField_iff _ _).1 hy _ hc
  rw [← hf]
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

include hpow in
theorem fixedField_algEquiv_pow_eq_one :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    ∀ τ : (IntermediateField.fixedField U) ≃ₐ[N] (IntermediateField.fixedField U), τ ^ l = 1 := by
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  intro τ
  obtain ⟨σ, h, e⟩ := fixedField_exists_lift_algEquiv N U hU τ
  have hk : ∀ (k : ℕ) (y : IntermediateField.fixedField U), (((τ ^ k) y : IntermediateField.fixedField U) : M) = (σ ^ k) (y : M) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, e]
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [hk, AlgEquiv.one_apply]
  exact (IntermediateField.mem_fixedField_iff _ _).1 y.2 _ (hpow σ h)

end Ab

end G
end PadicSections
