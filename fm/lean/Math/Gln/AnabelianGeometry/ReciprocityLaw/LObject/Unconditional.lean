import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspCyclotomic
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem lObjectTheorem_holds : LObjectTheorem :=
  LObject.lObjectTheorem_of_branchCycle typeOfModel LObject.cuspCyclotomic

theorem lObjectArtinValues : LObjectArtinValues := LObject.lObjectArtinValues

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
