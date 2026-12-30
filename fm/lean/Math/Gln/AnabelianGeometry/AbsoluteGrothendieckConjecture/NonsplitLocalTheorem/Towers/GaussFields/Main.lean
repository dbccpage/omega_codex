import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.InertiaRestriction

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71
open AbsoluteGrothendieck.CrossedProductExtension.L0
variable (p : ℕ) [Fact p.Prime]

theorem w71_Ex : GaussPointExistence₃ p := Ex.ex_main p (Gf.isCompatibleRootsOfUnity_eps p) (Gf.nonempty_gaussField p)

end AbsoluteGrothendieck.CrossedProductExtension.W71
end
