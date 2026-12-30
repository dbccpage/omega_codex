import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.LevelExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
variable (p : ℕ) [Fact p.Prime]
theorem levelTrees_of_quotient (hQ : Quo_Cut p) : LevelTrees p := levelTrees_of_markedTreeAction p (MarkedGraphOfGroups.graphPresentation_holds p) (MarkedGraphOfGroups.graphOfGroupsFunctoriality_holds p) (MarkedGraphOfGroups.markedTreeAction_holds p) hQ
end AbsoluteGrothendieck.LevelTreeComparison.Lv
