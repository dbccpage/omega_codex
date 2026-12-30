import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Artin
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspCharacter
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspSequence
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Places
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Resolution
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ZetaProduct
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ShapiroDeterminants
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.SecondHomologyCharacter
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.SecondHomologyCyclotomic
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Transfer
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Values
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem LObject.lObjectTheorem_of_branchCycle (riemann : TypeOfModel)
    (branchCycle : CuspCyclotomic) : LObjectTheorem :=
  lObjectTheorem_of transferUnique transferOfProduct foxResolution (valueOnCocycles foxResolution)
    shapiro cuspSequence frobeniusCycles topCharacter cuspCharacter
    (fun K _ _ X h => (curveOverIffModel K K X).1 ((curveIffCurveOver K X).1 h))
    (topCyclotomic riemann cuspCharacter branchCycle) branchCycle

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
