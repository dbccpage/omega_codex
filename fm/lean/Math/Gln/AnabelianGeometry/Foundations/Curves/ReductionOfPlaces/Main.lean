import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.FromMinimalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Additivity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorPoles
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorExists
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.DimensionUpperBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace G
namespace K

open PadicSections.K

theorem reductionOfPlaces_of_degDrop_of_riemannRoch (hDim : RCore0_DimRed.{0}) (hDD : RCore0_DegDrop.{0})
    (hRR : PadicSections.V.RiemannRochAlgClosed.{0}) : Api_RedPlace5G.{0} :=
  reductionOfPlaces_of_minimalDivisor (minimalDivisorExists_of_dim_of_poleDegree hDim poleDegreeEqFieldDegree_holds) minimalDivisorIsPoleDivisor_holds (minimalDivisorDegreeUpperBound_of_isPoleDivisor minimalDivisorIsPoleDivisor_holds)
    (minimalDivisorDegreeLowerBound_of_riemannRoch hRR) RPlaceA_addG hDim hDD poleDegreeEqFieldDegree_holds

end K
end G
end PadicSections
