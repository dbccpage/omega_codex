import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.LevelTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.SingleLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.Exactness

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
variable (p : ℕ) [Fact p.Prime]
theorem oneCuspOpenSubgroup_of_levelTrees (hL : LevelTrees p) : OneCaseStatement p := oneCuspOpenSubgroup_of_presentation p (MarkedGraphOfGroups.graphPresentation_holds p) (MarkedGraphOfGroups.graphOfGroupsFunctoriality_holds p) hL
end AbsoluteGrothendieck.LevelTreeComparison.Lv
