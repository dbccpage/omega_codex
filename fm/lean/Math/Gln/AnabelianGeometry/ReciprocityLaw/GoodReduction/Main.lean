import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Completion
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Decomposition
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Homology
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Kummer
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.WeilFunctionalEquation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction

theorem localGoodReduction (jacobian : ClassGroupLocal) : LocalGoodReduction :=
  localGoodReduction_of kummer decompositionGroup completionResidue weilReciprocal jacobian

theorem goodReduction (jacobian : ClassGroupLocal) : Step.GoodReduction :=
  goodReduction_of (localGoodReduction jacobian)

theorem compatibleOfCurve (jacobian : ClassGroupLocal) (ramified : ClassGroupGlobal)
    (base : Step.BaseChange) : Step.CompatibleOfCurve :=
  compatibleOfCurve_of base (homologyFinitelyRamified_of kummer ramified) (goodReduction jacobian)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
