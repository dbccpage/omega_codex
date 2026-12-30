import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.StepExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.AlgebraicForms


section

namespace AbsoluteGrothendieck.CrossedProductExtension.W72
open AbsoluteGrothendieck.CrossedProductExtension.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_embeddings_of_transports₂_atEveryPrime (hE : GaussPointExistence₃AtEveryPrime p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExistAtEveryPrime p) : StepsExistAtEveryPrime p :=
  Sex.step_exists_main_atEveryPrime p hE hM hP

end AbsoluteGrothendieck.CrossedProductExtension.W72

end
