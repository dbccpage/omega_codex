import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Assembly.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Assembly.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Purity.MainTheorems

namespace ProPGrothendieck.MarkedExtensions₂.L
open PadicSections.G.PurityGeneralLinear
theorem weightsOnCurve_holds : B.WeightsOnCurveExactConstants := weightsOnCurve_of purityMain_LC purityMain_k0 purityMain_W2 tf_holds₃ tm_holds₄ purity_fundamentalIdentity
theorem markedExtension_head : WK ∧ MarkedExtensions₂.DenseActionsArePure := ⟨B.wk_of weightsOnCurve_holds, B.B0_and_BC_of_KW.2 weightsOnCurve_holds⟩
end ProPGrothendieck.MarkedExtensions₂.L
