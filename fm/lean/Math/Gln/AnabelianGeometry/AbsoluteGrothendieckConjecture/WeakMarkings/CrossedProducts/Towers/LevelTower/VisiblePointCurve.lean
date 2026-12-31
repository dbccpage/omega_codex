import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ClassFromTower

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower
variable (p : ℕ) [Fact p.Prime]

theorem visibleClassFromTower_holds₁₀ (hI : In p) : W82.VisibleClassFromTower p := ClassFromTower₅.visibleClassFromTower_of_inputs₂ hI

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower
end
