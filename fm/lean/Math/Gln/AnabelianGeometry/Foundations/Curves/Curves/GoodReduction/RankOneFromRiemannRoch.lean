import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.LiftingRiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.ReductionIntoRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DegreeDrop

namespace PadicSections
namespace K

open V

theorem rankOne_placeReduction_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_RedPlace5.{0} :=
  RPlace_main finrank_reductionSpan_eq RDegDrop_main hRR

theorem rankOne_unitReduction_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_RedUnit5.{0} :=
  (RUnitTop_main hRR).1

theorem reduction_principal_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : ReductionKeepsPrincipalRankOne.{0} :=
  (RUnitTop_main hRR).2

theorem rankOne_riemannRochSpaceLift_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_LiftL5.{0} :=
  RLiftL_main finrank_reductionSpan_eq (RPlaceInto_main (rankOne_unitReduction_of_riemannRoch hRR))

theorem rankOne_residueDisc_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : ResidueDiscExpansionRankOne.{0} :=
  RDisc5_main (rankOne_placeReduction_of_riemannRoch hRR) (rankOne_unitReduction_of_riemannRoch hRR)

end K
end PadicSections
