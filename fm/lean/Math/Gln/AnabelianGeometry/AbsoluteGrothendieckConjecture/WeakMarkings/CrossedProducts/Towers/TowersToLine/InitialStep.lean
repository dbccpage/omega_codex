import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.InertiaRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.QuotientLatticePoint

section
namespace AbsoluteGrothendieck.WeakMarkings.U.W80
open AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.W71
variable (p : ℕ) [Fact p.Prime]

theorem oneStepClusters_holds₂ : StepZeroStatement p := Mult.step0_main p (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p)

end AbsoluteGrothendieck.WeakMarkings.U.W80
end
