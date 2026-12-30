import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.Ramification
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.Conjugacy

namespace PadicSections
namespace G

theorem ramification_and_conjugacy_of_fund_of_lift (hFund : FundamentalIdentityRamification) (hLift : WildInertiaLifting) :
    RamificationFromInertia ∧ ValuationRingConjugacy :=
  ⟨ramificationFromInertia_of_fund_of_lift hFund hLift, valuationRingConjugacy_holds⟩

end G
end PadicSections
