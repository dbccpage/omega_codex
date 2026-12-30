import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.RankOne
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.ExistenceOverPoint
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.ResidueField

noncomputable section

namespace PadicSections
namespace G

theorem ratFuncClosure_valuation_rings : RatFuncClosureValuationRings := by
  intro F _ _
  exact ⟨fun w hw => ratFuncClosure_valuationSubring_rank_one F w hw, fun t₀ => exists_valuationSubring_over_rational_point F t₀,
    fun w _ t₀ ht => rationalPlace_residueField_card F t₀ w ht⟩

end G
end PadicSections
