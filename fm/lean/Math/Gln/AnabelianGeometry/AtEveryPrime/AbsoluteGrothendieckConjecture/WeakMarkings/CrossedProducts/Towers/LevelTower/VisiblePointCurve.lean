import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.VisiblePointCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ClassFromTower

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower
variable (p : ℕ) [Fact p.Prime]

theorem visibleClassFromTower_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : W82.VisibleClassFromTowerAtEveryPrime p := ClassFromTower₅.visibleClassFromTower_of_inputs₂_atEveryPrime hI

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower

end
