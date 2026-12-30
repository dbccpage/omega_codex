import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.RestrictionOfPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.IndependenceOfPlace

namespace PadicSections
namespace G

theorem towerOrderUnitExists_ofLoc (hL : LocalUnitExists) (hFd : LayersAreFunFields) : TowerOrderUnitExists :=
  towerOrderUnitExists_of placeRestrictionMatched_holds hL (localUnitsAgree_of hFd)

end G
end PadicSections
