import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.LimitFromParts
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.TowerUp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.GenericPlaceUnique
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.PlacesExist
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem towerReduction_and_base_of_lifting (hgen : GenusInvariantUnderConstantExtension) (hL : DivisibleDivisorFunctionLifting) (hPl : TowerPlaceReduction) :
    TowerReductionExists ∧ BaseReductionDatum := by
  obtain ⟨hRP, hRU, hRPr, -⟩ := F0_holds
  have hC := constantCurve_goodReduction_of_genus_invariant hgen hRP hRU
  have hRes := tower_residue_map_exists_of_parts hC constant_and_generic_places_exist trivial_inertia_iff_unramified towerLayersDirected_main
    (unramifiedTowerLifts_of_functionLifting hL)
  exact ⟨towerReduction_of_residue_galois_places hC hRP hRPr generic_place_unique hRes
      (tower_galois_iso_residue_compatible trivial_inertia_iff_unramified towerLayersDirected_main) hPl,
    base_reduction_datum_of_funField hC hRP hRPr (funFieldPlacesUnique_of_genericPlaceUnique generic_place_unique)⟩

end G
end PadicSections
