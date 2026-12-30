import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.InertiaRestriction

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W71
open AbsoluteGrothendieck.WeakMarkings.U.L0
variable (p : ℕ) [Fact p.Prime]

theorem w71_Ex : GaussFieldDataExistence p := Ex.ex_main p (Gf.isCompatibleRootsOfUnity_eps p) (Gf.nonempty_gaussField p)

end AbsoluteGrothendieck.WeakMarkings.U.W71
end
