import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.InitialStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.QuotientLatticePoint


section

namespace AbsoluteGrothendieck.CrossedProductExtension.W80
open AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.W71
variable (p : ℕ) [Fact p.Prime]

theorem oneStepClusters_holds₄_atEveryPrime : StepZeroStatementAtEveryPrime p := Mult.step0_main_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p)

end AbsoluteGrothendieck.CrossedProductExtension.W80

end
