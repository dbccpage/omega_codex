import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.SolutionExistence

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorSeventhStatement_holds : PlaceDivisorSeventhStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d hd
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  exact ⟨Cv.normalizedTheta_base_eq_one hC hc Φ hd, fun D hD => Cv.thetaDeterminant_eq_zero_iff_ell_ne_zero hC hc Φ hd hD,
    fun Z hZ => Cv.exists_Rr_of_deg_eq_genus hC hc Φ hd hZ⟩

end PadicSections.G.ThetaVarieties
