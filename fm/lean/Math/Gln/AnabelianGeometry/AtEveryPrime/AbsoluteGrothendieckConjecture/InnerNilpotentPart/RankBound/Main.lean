import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.RankOnFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.TorsionFibres

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
open AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo

theorem nilpotentPartRankLeTwo_of_steps (p : ℕ) [Fact p.Prime] (hAN : MatrixFamilyRankLeTwo p) (hBAS : BasicProperties₂AtEveryPrime p) (hCYC : SenOperatorCyclicRelationAtEveryPrime p) : NilpotentPartRankLeTwoAtEveryPrime p :=
  rk_of p hAN hBAS hCYC (AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses.foxFibresAtTorsionPoints_holds_atEveryPrime p)

end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
