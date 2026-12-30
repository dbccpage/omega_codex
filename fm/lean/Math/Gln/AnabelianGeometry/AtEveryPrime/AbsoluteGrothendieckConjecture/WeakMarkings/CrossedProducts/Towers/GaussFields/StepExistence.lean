import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.StepExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.AlgebraicForms


section

namespace AbsoluteGrothendieck.WeakMarkings.U.W72
open AbsoluteGrothendieck.WeakMarkings.U.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_embeddings_of_transports_atEveryPrime (hE : GaussFieldDataExistenceAtEveryPrime p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExistAtEveryPrime p) : StepsExistAtEveryPrime p :=
  Sex.stepsExist_of_hypotheses_holds_atEveryPrime p hE hM hP

end AbsoluteGrothendieck.WeakMarkings.U.W72

end
