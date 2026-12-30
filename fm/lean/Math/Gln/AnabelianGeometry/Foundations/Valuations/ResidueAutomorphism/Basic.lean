import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.ResidueActionHomomorphism

noncomputable section
namespace PadicSections
namespace G

section
variable {F M L T : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  (B : ValuationSubring M) (r : B →+* T)
  (hB : ∀ (σ : M ≃ₐ[F] M) (x : M), σ x ∈ B ↔ x ∈ B)
  (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1) (hrs : Function.Surjective r)
  (hrL : ∀ c : L, ∃ a : F, ∃ h : algebraMap F M a ∈ B, r ⟨_, h⟩ = algebraMap L T c)

include hrL in
theorem residueHom_algebraMap (σ : M ≃ₐ[F] M) (c : L) :
    ResidueActionRingHom B r hB hr hrs σ (algebraMap L T c) = algebraMap L T c := by
  obtain ⟨a, h, e⟩ := hrL c
  rw [← e, residueActionRingHom_r]
  congr 1
  exact Subtype.ext (σ.commutes a)

def ResidueFieldAut (σ : M ≃ₐ[F] M) : T ≃ₐ[L] T :=
  AlgEquiv.ofRingEquiv (f := {
      toFun := ResidueActionRingHom B r hB hr hrs σ
      invFun := ResidueActionRingHom B r hB hr hrs σ⁻¹
      left_inv := fun t => by rw [residueActionRingHom_mul, inv_mul_cancel, residueActionRingHom_one]
      right_inv := fun t => by rw [residueActionRingHom_mul, mul_inv_cancel, residueActionRingHom_one]
      map_mul' := map_mul _
      map_add' := map_add _ })
    (residueHom_algebraMap B r hB hr hrs hrL σ)

def ResidueFieldAutHom : (M ≃ₐ[F] M) →* (T ≃ₐ[L] T) where
  toFun := ResidueFieldAut B r hB hr hrs hrL
  map_one' := AlgEquiv.ext fun t => residueActionRingHom_one B r hB hr hrs t
  map_mul' σ τ := AlgEquiv.ext fun t => (residueActionRingHom_mul B r hB hr hrs σ τ t).symm

theorem residueFieldAutHom_r (σ : M ≃ₐ[F] M) (b : B) :
    ResidueFieldAutHom B r hB hr hrs hrL σ (r b) = r ⟨σ b, (hB σ b).2 b.2⟩ :=
  residueActionRingHom_r B r hB hr hrs σ b

end

end G
end PadicSections
