import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.GeometricSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.StableFiniteSet

noncomputable section

namespace PadicSections
namespace G

open GeometricTowerFields

def AutFixedField {K : Type} [Field K] (σ : HE.GK K) : IntermediateField K (HE.Cl K) where
  carrier := {y | σ y = y}
  mul_mem' := fun {a b} (ha : σ a = a) (hb : σ b = b) => show σ (a * b) = a * b by
    rw [map_mul, ha, hb]
  add_mem' := fun {a b} (ha : σ a = a) (hb : σ b = b) => show σ (a + b) = a + b by
    rw [map_add, ha, hb]
  algebraMap_mem' := fun r => σ.commutes r
  inv_mem' := fun a (ha : σ a = a) => show σ a⁻¹ = a⁻¹ by rw [map_inv₀, ha]

theorem geometricSubgroup_apply_eq_self {p : ℕ} {K : Type} [Field K] {σ : HE.GK K} (hσ : σ ∈ GeometricSubgroup₂ p K)
    (y : HE.Cl K) (hy : y ∈ LL p K) : σ y = y := by
  have h : LL p K ≤ AutFixedField σ := IntermediateField.adjoin_le_iff.2
    (fun c hc => geometricSubgroup₂_fix hσ ⟨c, hc⟩)
  exact h hy

def GeometricAutOverConstantExt {p : ℕ} {K : Type} [Field K] (σ : GeometricSubgroup₂ p K) : HE.Cl K ≃ₐ[LL p K] HE.Cl K :=
  { (σ : HE.GK K).toRingEquiv with
    commutes' := fun c => geometricSubgroup_apply_eq_self σ.2 c c.2 }

theorem galois_apply_mem_adjoin_of_stable {p : ℕ} {K : Type} [Field K] (X : Finset (HE.Cl K))
    (hX : ∀ (σ : HE.GK K), ∀ x ∈ X, σ x ∈ X) (σ : GeometricSubgroup₂ p K) (y : HE.Cl K)
    (hy : y ∈ IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K))) :
    (σ : HE.GK K) y ∈ IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K)) := by
  have h : (IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K))).map
      ((GeometricAutOverConstantExt σ : HE.Cl K ≃ₐ[LL p K] HE.Cl K) : HE.Cl K →ₐ[LL p K] HE.Cl K) ≤
      IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K)) := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact IntermediateField.subset_adjoin _ _ (hX σ x hx)
  exact h ⟨y, hy, rfl⟩

def GeometricRestrictAdjoin {p : ℕ} {K : Type} [Field K] (X : Finset (HE.Cl K))
    (hX : ∀ (σ : HE.GK K), ∀ x ∈ X, σ x ∈ X) :
    GeometricSubgroup₂ p K →* (IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K)) ≃ₐ[LL p K]
      IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K))) where
  toFun σ :=
    { toFun := fun y => ⟨(σ : HE.GK K) y, galois_apply_mem_adjoin_of_stable X hX σ y y.2⟩
      invFun := fun y => ⟨((σ⁻¹ : GeometricSubgroup₂ p K) : HE.GK K) y, galois_apply_mem_adjoin_of_stable X hX σ⁻¹ y y.2⟩
      left_inv := fun y => Subtype.ext (by
        show ((σ : HE.GK K)⁻¹) ((σ : HE.GK K) y) = y
        rw [AlgEquiv.aut_inv]; exact (σ : HE.GK K).symm_apply_apply _)
      right_inv := fun y => Subtype.ext (by
        show (σ : HE.GK K) (((σ : HE.GK K)⁻¹) y) = y
        rw [AlgEquiv.aut_inv]; exact (σ : HE.GK K).apply_symm_apply _)
      map_mul' := fun y z => Subtype.ext (map_mul (σ : HE.GK K) _ _)
      map_add' := fun y z => Subtype.ext (map_add (σ : HE.GK K) _ _)
      commutes' := fun c => Subtype.ext (geometricSubgroup_apply_eq_self σ.2 c c.2) }
  map_one' := by ext y; rfl
  map_mul' := fun σ τ => by ext y; rfl

theorem geometricRestrictAdjoin_apply {p : ℕ} {K : Type} [Field K] (X : Finset (HE.Cl K))
    (hX : ∀ (σ : HE.GK K), ∀ x ∈ X, σ x ∈ X) (σ : GeometricSubgroup₂ p K)
    (y : IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K))) :
    ((GeometricRestrictAdjoin X hX σ y : IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K))) : HE.Cl K) =
      (σ : HE.GK K) y := rfl

end G
end PadicSections
