import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ExistenceOfLocal
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.Main
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
theorem existsDiscExpansion_holds (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (h9 : M9) (hCn : ModelConstantsStatement) (hL0 : L0) (hAx : AxLemma₄) : ExistsDiscExpansion :=
  existsDiscExpansion_isAwayFromConstantTerms_loc h0 h3 h9 hL0 (LocalExpansionCoefficients.regularDiscExpansion_holds h1 h2 hCn hAx)
end PadicSections.G.LocalCurveModels
