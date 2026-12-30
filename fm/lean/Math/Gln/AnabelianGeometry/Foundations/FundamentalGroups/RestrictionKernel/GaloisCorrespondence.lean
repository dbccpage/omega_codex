import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.Restriction

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem mem_closedSubgroup_of_restrict_eq_one {E K : IntermediateField L A} (h : E ≤ K) [IsGalois L K] [Normal L E]
    (H : Subgroup (K ≃ₐ[L] K)) (hH : IsClosed (H : Set (K ≃ₐ[L] K)))
    (hfin : ∀ x : K, x ∈ IntermediateField.fixedField H → (x : A) ∈ E)
    (g : K ≃ₐ[L] K) (hg : restrictNormalOfLE h g = 1) : g ∈ H := by
  have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup (K ≃ₐ[L] K))
  have : g ∈ (IntermediateField.fixedField H).fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have := (restrictNormalOfLE_ker h g).1 hg ⟨x, hfin x hx⟩ x rfl
    exact Subtype.ext this
  rw [hfix] at this
  exact this

theorem isGalois_fixedField_of_isClosed_normal {K : IntermediateField L A} [IsGalois L K]
    (H : Subgroup (K ≃ₐ[L] K)) (hH : IsClosed (H : Set (K ≃ₐ[L] K))) (hn : H.Normal) :
    IsGalois L (IntermediateField.fixedField H) := by
  have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup (K ≃ₐ[L] K))
  refine (InfiniteGalois.normal_iff_isGalois _).1 ?_
  have e : (IntermediateField.fixedField H).fixingSubgroup = H := hfix
  rw [e]; exact hn

end G
end PadicSections

end
