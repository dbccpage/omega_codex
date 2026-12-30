import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.AlgebraicForms

section
namespace AbsoluteGrothendieck.WeakMarkings.U.W72
open AbsoluteGrothendieck.WeakMarkings.U.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_embeddings_of_transports (hE : GaussFieldDataExistence p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExist p) : StepsExist p :=
  Sex.stepsExist_of_hypotheses_holds p hE hM hP

end AbsoluteGrothendieck.WeakMarkings.U.W72
end
