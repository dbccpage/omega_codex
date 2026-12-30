import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.FrattiniSurjection

namespace PadicSections
namespace G
namespace FrattiniImageProof

theorem frattiniSeriesImage_holds : PadicSections.G.TowerRestriction.FrattiniSeriesImage := by
  intro G G' _ _ _ _ _ _ _ _ f hc hs l j
  exact PadicSections.G.FrattiniImageInduction.map_frattiniSeries_of_surjective G G' f hc hs l j

end FrattiniImageProof
end G
end PadicSections
