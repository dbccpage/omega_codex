import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.FromMinimalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.Additivity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorExists
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.RiemannRochSpaceUpperBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace K

theorem RPlace_main (hDim : RCore0_DimRed.{0}) (hDD : RCore0_DegDrop.{0})
    (hRR : PadicSections.V.RiemannRochAlgClosed.{0}) : PadicSections.V.Api_RedPlace5.{0} :=
  RPlaceG_main (RPlaceKEx_main hDim poleDegreeEqFieldDegree_holds) minimal_divisor_eq_pole_divisor_reduction (minimal_divisor_deg_le minimal_divisor_eq_pole_divisor_reduction)
    (RPlaceKLo_main hRR) RPlaceA_add hDim hDD poleDegreeEqFieldDegree_holds

end K
end PadicSections
