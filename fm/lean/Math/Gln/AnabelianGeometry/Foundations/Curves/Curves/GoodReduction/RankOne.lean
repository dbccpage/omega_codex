import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOneFromRiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace K

open V

theorem rankOne_placeReduction : Api_RedPlace5.{0} := rankOne_placeReduction_of_riemannRoch riemannRoch_algClosed
theorem rankOne_unitReduction : Api_RedUnit5.{0} := rankOne_unitReduction_of_riemannRoch riemannRoch_algClosed
theorem reduction_principal_closed_rank_one : ReductionKeepsPrincipalRankOne.{0} := reduction_principal_of_riemannRoch riemannRoch_algClosed
theorem rankOne_riemannRochSpaceLift : Api_LiftL5.{0} := rankOne_riemannRochSpaceLift_of_riemannRoch riemannRoch_algClosed
theorem rankOne_residueDisc : ResidueDiscExpansionRankOne.{0} := rankOne_residueDisc_of_riemannRoch riemannRoch_algClosed

end K
end PadicSections
