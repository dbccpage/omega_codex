import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Reduction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.IndexIntersection
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Conclusion
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Chain
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.CharacterCount
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Density
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Index
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.PullbackCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Schreier

namespace PadicSections
namespace G

theorem freeOfSchreierCount_holds (l : ℕ) : FreeOfSchreierCount l :=
  freeOfSchreierCount_of_parts cgA1Dense_holds cgA1Chain_holds cgA1Schreier_holds cgA1Index_holds cgA1Count_holds
    cgA1Idx_holds cgA1Lift_holds cgA1Final_holds l

end G
end PadicSections
