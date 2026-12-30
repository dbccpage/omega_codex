import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.StepExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.PullbackForms


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_transportsAndPairsExist₂_atEveryPrime (hE : ClosedGroupDataExist₂AtEveryPrime p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExistAtEveryPrime p) : StepsExistAtEveryPrime p :=
  Sex.stepExistence_holds_atEveryPrime p hE hM hP

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72

end
