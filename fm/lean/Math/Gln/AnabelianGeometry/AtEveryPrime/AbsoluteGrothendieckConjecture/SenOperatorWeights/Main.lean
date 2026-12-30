import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Functoriality


namespace AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem senFunctoriality_holds_atEveryPrime : Fun_Cut_atEveryPrime p := by apply SenAtEveryPrime.sen_functoriality

theorem cocycleTwist_holds_atEveryPrime : Sec_Cut_atEveryPrime p := by apply Sec.sc_sec_atEveryPrime

end AbsoluteGrothendieck.OpenSubgroupModule
