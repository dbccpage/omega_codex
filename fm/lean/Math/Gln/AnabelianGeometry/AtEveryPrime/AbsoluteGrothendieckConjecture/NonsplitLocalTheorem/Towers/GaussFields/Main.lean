import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.InertiaRestriction

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71
open AbsoluteGrothendieck.CrossedProductExtension.L0
variable (p : ℕ) [Fact p.Prime]

theorem w71_Ex_atEveryPrime : GaussPointExistence₃AtEveryPrime p := Ex.ex_main_atEveryPrime p (Gf.isCompatibleRootsOfUnity_eps p) (Gf.nonempty_gaussField p)

end AbsoluteGrothendieck.CrossedProductExtension.W71

end
