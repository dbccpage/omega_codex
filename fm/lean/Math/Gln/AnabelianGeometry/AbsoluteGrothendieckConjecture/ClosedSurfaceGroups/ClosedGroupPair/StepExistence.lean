import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.PullbackForms

section
namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_existence (hE : ClosedGroupDataExist p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExist p) : StepsExist p :=
  Sex.step_existence_holds p hE hM hP

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.W72
end
