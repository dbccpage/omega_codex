import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidue
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Statement

noncomputable section

namespace PadicSections
namespace G

def InfinitelyManyPlacesOfFrobenius : Prop := RatFuncUnpairedPointSubsingleton → FrobeniusExistsAtValuationRing → InfiniteUnitInertialPairs

end G
end PadicSections
