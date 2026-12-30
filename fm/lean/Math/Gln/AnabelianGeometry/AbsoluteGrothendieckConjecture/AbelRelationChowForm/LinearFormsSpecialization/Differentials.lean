import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
noncomputable section
open Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {E : IntermediateField ℂ_[p] CC}

def isDerivationAlong (φ : E →ₐ[ℂ_[p]] CC) (L : Subfield CC) (D : CC → CC) : Prop :=
  (∀ r, φ r ∈ L) ∧ (∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b) ∧
    (∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) ∧ ∀ a : ℂ_[p], D (algebraMap ℂ_[p] CC a) = 0

def hasRelativeDerivative (u w : E) : Prop :=
  ∃ w' : E, ∀ (φ : E →ₐ[ℂ_[p]] CC) (L : Subfield CC) (D : CC → CC), isDerivationAlong φ L D →
    D (φ w) = φ w' * D (φ u)

theorem derivationAlong_zero {φ : E →ₐ[ℂ_[p]] CC} {L : Subfield CC} {D : CC → CC} (h : isDerivationAlong φ L D) : D 0 = 0 := by
  have := h.2.1 0 L.zero_mem 0 L.zero_mem
  rw [add_zero] at this
  linear_combination -this

theorem derivationAlong_one {φ : E →ₐ[ℂ_[p]] CC} {L : Subfield CC} {D : CC → CC} (h : isDerivationAlong φ L D) : D 1 = 0 := by
  have := h.2.2.2 1
  rwa [map_one] at this

theorem isDerivationAlong_inv {φ : E →ₐ[ℂ_[p]] CC} {L : Subfield CC} {D : CC → CC} (h : isDerivationAlong φ L D) (a : CC)
    (ha : a ∈ L) : D a⁻¹ = -(a⁻¹) ^ 2 * D a := by
  by_cases h0 : a = 0
  · subst h0
    simp [derivationAlong_zero h]
  have := h.2.2.1 a ha a⁻¹ (L.inv_mem ha)
  rw [mul_inv_cancel₀ h0, derivationAlong_one h] at this
  have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ h0
  linear_combination (-a⁻¹) * this - D a⁻¹ * hinv

theorem exists_intermediateField_hasRelativeDerivative (u : E) : ∃ S : IntermediateField ℂ_[p] E, ∀ w : E, w ∈ S ↔ hasRelativeDerivative u w := by
  refine ⟨{ carrier := {w | hasRelativeDerivative u w}
            mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_, algebraMap_mem' := ?_,
            inv_mem' := ?_ }, fun w => Iff.rfl⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨x * b + y * a, fun φ L D h => ?_⟩
    rw [map_mul, h.2.2.1 _ (h.1 x) _ (h.1 y), ha φ L D h, hb φ L D h, map_add, map_mul, map_mul]
    ring
  · exact ⟨0, fun φ L D h => by rw [map_one, derivationAlong_one h, map_zero, zero_mul]⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun φ L D h => ?_⟩
    rw [map_add, h.2.1 _ (h.1 x) _ (h.1 y), ha φ L D h, hb φ L D h, map_add]
    ring
  · exact ⟨0, fun φ L D h => by simp [derivationAlong_zero h]⟩
  · intro c
    exact ⟨0, fun φ L D h => by rw [AlgHom.commutes, h.2.2.2 c, map_zero, zero_mul]⟩
  · rintro x ⟨a, ha⟩
    refine ⟨-(x⁻¹) ^ 2 * a, fun φ L D h => ?_⟩
    rw [map_inv₀, isDerivationAlong_inv h _ (h.1 x), ha φ L D h, map_mul, map_neg, map_pow, map_inv₀]
    ring

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
