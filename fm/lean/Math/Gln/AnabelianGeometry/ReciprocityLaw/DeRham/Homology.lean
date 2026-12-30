import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.HomologySum
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Kummer
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.WeilFunctionalEquation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

theorem homologyIsSum (fourteen : AbelianCuspForms.GaloisFormAllNumberFields) (faltings : ProPGrothendieck.FW.F1)
    (classGroup : Reduction.ClassGroupGlobal) (weil : ClassGroupWeil) : HomologyIsSum :=
  homologyIsSum_of fourteen faltings Reduction.kummer Reduction.weilReciprocal classGroup weil

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
