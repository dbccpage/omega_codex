import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part07
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.EqualCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Hurwitz

noncomputable section

namespace PadicSections
namespace G

theorem reductionFixedPlacesCountEq_holds : ReductionFixedPlacesCountEq :=
  layer_fixedPlaceCountEq_of_genera fixedPlaceCountEq_holds grdOne2StabF_holds
    (residueCurve_isFunField_of_stable grdOne2StabF_holds) layer_residue_galois_prime_power_degree

theorem towerGoodReductionWithCounts_of_comm_of_fixed_places_count (hAb : ResiduePlaceStabilizerCommutative) (hI : ReductionFixedPlacesCountEqAtCusp) : TowerGoodReductionWithCounts :=
  towerGoodReduction_of_countEq hAb reductionFixedPlacesCountEq_holds hI

end G
end PadicSections
