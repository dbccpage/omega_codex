import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.PlacesAtInfinity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.SingleDisc
namespace PadicSections.G.LocalCurveModels
theorem existsDiscExpansion_isAwayFromConstantTerms_loc (h0 : M0) (h3 : M3) (h9 : M9) (hL0 : L0) (hloc : RegularDiscExpansion) : ExistsDiscExpansion :=
  existsDiscExpansion_isAwayFromConstantTerms (discsAtInfinityExist_holds h0 h3 h9) (discExpansionExists_isAwayFromConstantTerms hL0 hloc)
end PadicSections.G.LocalCurveModels
