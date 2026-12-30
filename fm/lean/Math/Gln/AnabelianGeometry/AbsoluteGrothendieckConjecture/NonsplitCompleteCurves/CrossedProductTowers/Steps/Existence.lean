import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Parts.Sexb

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.W72
open AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_transportsAndPairsExist (hE : BasicObjectsExist p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExist p) : StepsExist p :=
  Sex.crossedProductTower_step_exists p hE hM hP

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.W72
end
