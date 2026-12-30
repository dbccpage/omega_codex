import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.FromInclusion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Inclusion
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.PlaceFromValue

namespace PadicSections
namespace G

theorem specialisationRespectsInertia_of_leaves (hA : ExistsPlaceWithInertiaStableValue) (hG : ChainTraceStableMemInertia) (hC : NormalisedChainInTower) : SpecialisationRespectsInertia :=
  specialisationRespectsInertia_of_le (specialisedInertiaLeStabiliser_of (existsPlaceWithInertiaStableTrace_of hA (stableValueImpliesStableTrace_of hC)) hG)

end G
end PadicSections
