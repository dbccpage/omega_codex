import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.ValuationSubringTrace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.ValuationSubringTransitivity

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem eq_one_of_preserves_trace_of_stabilizer_restrict {E K : IntermediateField L A} (h : E ≤ K) [IsGalois L K] [Normal L E]
    (W : ValuationSubring K) (τ : E ≃ₐ[L] E)
    (hτ : ∀ a, τ a ∈ valuationSubringTrace h W ↔ a ∈ valuationSubringTrace h W)
    (hstab : ∀ u : K ≃ₐ[L] K, (∀ b, u b ∈ W ↔ b ∈ W) → restrictNormalOfLE h u = 1) : τ = 1 := by
  obtain ⟨t, ht⟩ := restrictNormalOfLE_surj h τ
  let W' : ValuationSubring K := W.comap (t : K →+* K)
  have hWW : ∀ y : E, (IntermediateField.inclusion h y ∈ W ↔
      IntermediateField.inclusion h y ∈ W') := by
    intro y
    change _ ↔ t (IntermediateField.inclusion h y) ∈ W
    have : t (IntermediateField.inclusion h y) = IntermediateField.inclusion h (τ y) := by
      rw [← ht]; exact (Subtype.ext (restrictNormalOfLE_spec h t y)).symm
    rw [this]
    exact (hτ y).symm
  obtain ⟨g, hg1, hg2⟩ := exists_fixing_algEquiv_conj_valuationSubring E K h inferInstance W W' hWW
  have hu : ∀ b, (t * g) b ∈ W ↔ b ∈ W := by
    intro b
    have := hg2 (g b)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  have h1 := hstab _ hu
  have hg' : restrictNormalOfLE h g = 1 := by
    refine (restrictNormalOfLE_ker h g).2 fun y y' hy => ?_
    have : y' = IntermediateField.inclusion h y := Subtype.ext hy
    rw [this, hg1 y]
  rw [map_mul, ht, hg', mul_one] at h1
  exact h1

end G
end PadicSections

end
