import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part06
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.PlacesAssembly
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Assembly
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Conjugacy
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.FixedPlaceAssembly
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.LayerInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.GaloisGroupIso

noncomputable section

namespace PadicSections
namespace G

theorem layerResidueUnramifiedOffPlaces_of_countEq (hAb : ResiduePlaceStabilizerCommutative) (hE : ReductionFixedPlacesCountEq)
    (hI : ReductionFixedPlacesCountEqAtCusp) : LayerResidueUnramifiedOffPlaces :=
  residueTowerPlaces_of_short cuspGroupStabilizesResiduePlace_holds
    (reducedCusps_injective_of_conj_of_comm residuePlaces_conjugate hAb)
    (layerResidueUnramifiedOffCuspPlaces_of_fixedPlaces (fixedPlaces_below_reducedCusps grdOneT1Phi_holds
      (residueCurve_isFunField_of_stable grdOne2StabF_holds) layer_fixedPlaces_over_cusps hE hI
      (reducedCusps_injective_of_conj_of_comm residuePlaces_conjugate hAb)))

theorem towerGoodReduction_of_countEq (hAb : ResiduePlaceStabilizerCommutative) (hE : ReductionFixedPlacesCountEq)
    (hI : ReductionFixedPlacesCountEqAtCusp) : TowerGoodReductionWithCounts :=
  towerGoodReduction_of_layerResidueUnramified (layerResidueUnramifiedOffPlaces_of_countEq hAb hE hI)

end G
end PadicSections
