import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.GroupTheory.DivisibleTorsionGroups.DivisibleOfCard

namespace PadicSections
namespace G

theorem torsionDivisibleOfCard_holds : PadicSections.G.TorsionDivisibleOfCard := by
  intro A _ l r hl h c x hx
  exact torsion_divisible_of_card_torsion A l r hl h c x hx

end G
end PadicSections
