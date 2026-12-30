import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.GaloisStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants

namespace PadicSections
namespace G

theorem valuationRingConjugacy_holds : ValuationRingConjugacy := by
  intro K _ w₁ w₂ h
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj w₁ w₂ h
  refine ⟨g, fun a => ?_⟩
  rw [← hg, HE.act, ValuationSubring.mem_comap]
  change g.symm (g a) ∈ w₁ ↔ a ∈ w₁
  rw [AlgEquiv.symm_apply_apply]

end G
end PadicSections
