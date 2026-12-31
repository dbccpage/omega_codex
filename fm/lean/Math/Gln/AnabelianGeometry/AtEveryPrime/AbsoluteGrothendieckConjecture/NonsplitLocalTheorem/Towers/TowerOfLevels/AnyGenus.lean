import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.AnyGenus
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.ClassFromTower

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
variable (p : ℕ) [Fact p.Prime]

theorem visibleClassFromTower_holds₁₃_atEveryPrime (hI : InAtEveryPrime p) : W82.VisibleClassFromTowerAtEveryPrime p := ClassFromTower₇.visibleClassFromTower_of_In_atEveryPrime hI

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower

end
