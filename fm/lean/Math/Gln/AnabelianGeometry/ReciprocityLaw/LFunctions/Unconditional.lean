import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.HasseWeilUnconditional
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Partial
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Unconditional

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

theorem entirenessCriterion_of_noPole (C : CurveSteps) (noPole : AbelianOfNoPole) :
    EntirenessCriterion :=
  entirenessCriterion_of galoisSteps C noPole (fun _ _ _ _ _ _ _ ι h => satisfiesHasseWeil h ι)
    fun _ _ _ _ _ _ _ _ => hasEntirePartialLFunction

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
