import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part08
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Abelian

noncomputable section

namespace PadicSections
namespace G

theorem cuspResiduePlacesDistinct_holds : CuspResiduePlacesDistinct :=
  reducedCusps_injective_of_conj_of_comm residuePlaces_conjugate residuePlaceStabilizer_comm

theorem of_unrI (hI : ReductionFixedPlacesCountEqAtCusp) : TowerGoodReductionWithCounts :=
  towerGoodReductionWithCounts_of_comm_of_fixed_places_count residuePlaceStabilizer_comm hI

end G
end PadicSections
