import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointFromStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses

namespace AbsoluteGrothendieck.W82
variable (p : ℕ) [Fact p.Prime]

theorem towerHasBranchPoint_holds₂ : L1.TowerHasBranchPoint p := towerBranchPoint_implication p (towerBranchPoint_hypotheses p) (visibleClassFromTower_holds₃ p)

end AbsoluteGrothendieck.W82
