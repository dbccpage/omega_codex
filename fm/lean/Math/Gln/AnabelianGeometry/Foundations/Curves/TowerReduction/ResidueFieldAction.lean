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
  (hrL : ∀ a : L, ∃ x : F, ∃ h : algebraMap F M x ∈ B, r ⟨_, h⟩ = algebraMap L T a)

include hrL in
theorem residueFieldHom_algebraMap (σ : M ≃ₐ[F] M) (a : L) :
    ResidueActionRingHom B r hB hr hrs σ (algebraMap L T a) = algebraMap L T a := by
  obtain ⟨x, h, e⟩ := hrL a
  rw [← e, residueActionRingHom_r]
  congr 1
  exact Subtype.ext (σ.commutes x)

def InducedResidueAut₂ (σ : M ≃ₐ[F] M) : T ≃ₐ[L] T :=
  AlgEquiv.ofRingEquiv (f := {
      toFun := ResidueActionRingHom B r hB hr hrs σ
      invFun := ResidueActionRingHom B r hB hr hrs σ⁻¹
      left_inv := fun t => by rw [residueActionRingHom_mul, inv_mul_cancel, residueActionRingHom_one]
      right_inv := fun t => by rw [residueActionRingHom_mul, mul_inv_cancel, residueActionRingHom_one]
      map_mul' := map_mul _
      map_add' := map_add _ })
    (residueFieldHom_algebraMap B r hB hr hrs hrL σ)

def InducedResidueAutHom : (M ≃ₐ[F] M) →* (T ≃ₐ[L] T) where
  toFun := InducedResidueAut₂ B r hB hr hrs hrL
  map_one' := AlgEquiv.ext fun t => residueActionRingHom_one B r hB hr hrs t
  map_mul' σ τ := AlgEquiv.ext fun t => (residueActionRingHom_mul B r hB hr hrs σ τ t).symm

theorem inducedResidueAutHom_r (σ : M ≃ₐ[F] M) (b : B) :
    InducedResidueAutHom B r hB hr hrs hrL σ (r b) = r ⟨σ b, (hB σ b).2 b.2⟩ :=
  residueActionRingHom_r B r hB hr hrs σ b

end

end G
end PadicSections
