import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Theta.Curve
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.ShiftLaws
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.ThetaConsequence

set_option autoImplicit false

open MumfordTateTateForms.LG.LevelRing

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

theorem levelStep (hF : FormsStep) : LevelStep := fun _ _ => Theta.exists_isLevel hF (shB_of stk)

theorem curveStep (hF : FormsStep) : CurveStep := Theta.curveStep_of_inRow hF (inRow_of stk)

end MainClauses.AnabelianReciprocity.ProP.Seeds
