import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Contraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Theorems

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts

theorem Gluing.loopOrders : Gluing.LoopOrders := AbsoluteGrothendieck.ProfiniteNodalTheorem.prescribedCuspOrders_holds

theorem contraction : Contraction := contraction_of Gluing.loopOrders

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
