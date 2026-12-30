import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.TrivialStabilizerOnLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem inertia_eq_singleton_one_of_stabilizer_restrict {E K : IntermediateField L A} (h : E ≤ K) [IsGalois L K] [Normal L E]
    (WE : ValuationSubring E)
    (hfix : ∀ W : ValuationSubring K, valuationSubringTrace h W = WE →
      ∀ u : K ≃ₐ[L] K, (∀ b, u b ∈ W ↔ b ∈ W) → restrictNormalOfLE h u = 1) :
    galoisInertiaSet L E WE = {1} := by
  let _ := intermediateFieldInclusionAlgebra h
  obtain ⟨W, hW⟩ := ptAvgVal_ext (F := E) (E := K) WE
  have hW' : valuationSubringTrace h W = WE := hW
  ext τ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hτ
    refine eq_one_of_preserves_trace_of_stabilizer_restrict h W τ ?_ (hfix W hW')
    rw [hW']
    exact hτ.1
  · rintro rfl
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp

end G
end PadicSections

end
