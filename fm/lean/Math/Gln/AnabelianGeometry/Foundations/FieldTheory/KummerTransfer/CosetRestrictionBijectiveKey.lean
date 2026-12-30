import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTransfer.RestrictionKey

noncomputable section

namespace PadicSections
namespace G
namespace GaloisKeyTransferCosetRestriction

open IntermediateField

variable {L T : Type} [Field L] [Field T] [Algebra L T]

theorem mem_of_fix [IsGalois L T] {H : Subgroup (T ≃ₐ[L] T)} (hH : IsClosed (H : Set (T ≃ₐ[L] T)))
    (s : T ≃ₐ[L] T) (hs : ∀ x ∈ fixedField H, s x = x) : s ∈ H := by
  have := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup (T ≃ₐ[L] T))
  have h2 : s ∈ (fixedField H).fixingSubgroup := (mem_fixingSubgroup_iff _ _).2 hs
  rw [this] at h2
  exact h2

theorem res_inj [IsGalois L T] {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H)
    (hH₁ : IsClosed (H₁ : Set (T ≃ₐ[L] T))) (hN : (H₁.subgroupOf H).Normal) (s t : H)
    (he : letI := alg h1; res h1 hN s = res h1 hN t) :
    (s : H ⧸ H₁.subgroupOf H) = t := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  apply mem_of_fix hH₁
  intro x hx
  have h3 := congrArg (fun e => ((e ⟨x, hx⟩ : fixedField H₁) : T)) he
  simp only [res_apply] at h3
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  rw [← h3, AlgEquiv.symm_apply_apply]

theorem res_surj [IsGalois L T] {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H)
    (hH : IsClosed (H : Set (T ≃ₐ[L] T))) (hN : (H₁.subgroupOf H).Normal)
    (τ : letI := alg h1; fixedField H₁ ≃ₐ[fixedField H] fixedField H₁) :
    ∃ t : H, (letI := alg h1; res h1 hN t) = τ := by
  let _ := alg h1
  have : IsScalarTower (fixedField H) (fixedField H₁) T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois (fixedField H) T := IsGalois.tower_top_of_isGalois L (fixedField H) T
  let e : T ≃ₐ[fixedField H] T := τ.liftNormal T
  let s : T ≃ₐ[L] T := e.restrictScalars L
  have hs : s ∈ H := by
    apply mem_of_fix hH
    intro x hx
    exact e.commutes ⟨x, hx⟩
  refine ⟨⟨s, hs⟩, ?_⟩
  ext x
  rw [res_apply]
  exact τ.liftNormal_commutes T x

end GaloisKeyTransferCosetRestriction
end G
end PadicSections

end
