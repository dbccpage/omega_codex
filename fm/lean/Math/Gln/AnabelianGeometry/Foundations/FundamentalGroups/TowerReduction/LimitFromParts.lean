import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseDatumFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.LimitFromAdjustment
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.GaussRingUniqueExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionSteps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.InertiaAndParameters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem towerReduction_of_residue_galois_places (hC : ConstantReductionRankOne) (hRP : Api_RedPlace5G.{0}) (hRPr : ReductionKeepsPrincipal.{0})
    (hPtB : GenericPlaceUnique) (hRes : TowerResidueMapExists) (hGal : TowerGaloisResidueIso) (hPl : TowerPlaceReduction) :
    TowerReductionExists :=
  towerReduction_of_base_and_tower (base_reduction_datum_of_funField hC hRP hRPr (funFieldPlacesUnique_of_genericPlaceUnique hPtB))
    (towerReductionOfBase_of_preReduction (towerPreReductionExists_of_steps (gaussRing_existsUnique_extension rank_one_over_place trivial_inertia_iff_unramified towerLayersDirected_main)
      hRes hGal hPl))

end G
end PadicSections
