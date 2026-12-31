import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.KernelCriterion

namespace PadicSections
namespace G

open KummerCharacterFamilies

theorem kummerZeroIffTrivialFamily_holds : KummerZeroIffTrivialFamily := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m m' x hx hx' hx0
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hQ := KummerTwistRatio.hasCoprimeFieldSizes_of_charP p l hp hl hpl D hR
  rw [kummerClassVanishes_iff_primaryPartCharacterFamily_mem p l hp hl hpl ka K hK D hR io ch hKo m x hx hx0, ← KummerTwistRatio.mk_one_iff,
    ← KummerTwistRatio.mk_one_iff,
    KummerTwistRatio.mk_primaryPartCharacterFamily_level_indep p l hp hl hpl D hR hKo hQ (le_max_left m m') hx hx0,
    KummerTwistRatio.mk_primaryPartCharacterFamily_level_indep p l hp hl hpl D hR hKo hQ (le_max_right m m') hx' hx0]

end G
end PadicSections
