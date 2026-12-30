import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.PullbackForms

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_transportsAndPairsExist₂ (hE : ClosedGroupDataExist₂ p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExist p) : StepsExist p :=
  Sex.stepExistence_holds p hE hM hP

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72
end
