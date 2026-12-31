import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.InitialStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.QuotientLatticePoint


section

namespace AbsoluteGrothendieck.WeakMarkings.U.W80
open AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.W71
variable (p : ℕ) [Fact p.Prime]

theorem oneStepClusters_holds₂_atEveryPrime : StepZeroStatementAtEveryPrime p := Mult.step0_main_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p)

end AbsoluteGrothendieck.WeakMarkings.U.W80

end
