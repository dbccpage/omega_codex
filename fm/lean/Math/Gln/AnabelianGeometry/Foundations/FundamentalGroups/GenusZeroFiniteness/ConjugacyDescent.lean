import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.CompactGroupStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.FrobeniusOnCuspsStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.FrobeniusLiftsConjugate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.ResiduePointsAgree
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.GoodPlaceStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.GeometricGroupStatement

namespace PadicSections
namespace G

def Fin0Dn : Prop :=
  StepResiduePoints → ResiduePointUnique → FrobeniusLiftsSamePoint → CuspGeneratorsGenerate → CocycleWeightSplitting → CocycleTrivial → GoodOfDegreeOneFrobenius →
    TripodGeometricGroup → Fin0DnC

end G
end PadicSections
