import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.InertiaRestriction

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W71
open AbsoluteGrothendieck.WeakMarkings.U.L0
variable (p : ℕ) [Fact p.Prime]

theorem w71_Ex_atEveryPrime : GaussFieldDataExistenceAtEveryPrime p := Ex.ex_main_atEveryPrime p (Gf.isCompatibleRootsOfUnity_eps p) (Gf.nonempty_gaussField p)

end AbsoluteGrothendieck.WeakMarkings.U.W71

end
