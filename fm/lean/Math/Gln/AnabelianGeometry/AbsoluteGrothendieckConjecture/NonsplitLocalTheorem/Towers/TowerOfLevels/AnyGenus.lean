import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.ClassFromTower

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
variable (p : ℕ) [Fact p.Prime]

theorem visibleClassFromTower_holds₁₃ (hI : In p) : W82.VisibleClassFromTower p := ClassFromTower₇.visibleClassFromTower_of_In hI

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower
end
