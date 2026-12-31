import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.RankOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.TorsionFibres

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo

theorem nilpotentPartRankLeTwo_of_steps (p : ℕ) [Fact p.Prime] (hAN : MatrixFamilyRankLeTwo p) (hBAS : BasicProperties₂ p) (hCYC : SenOperatorCyclicRelation p) : NilpotentPartRankLeTwo p :=
  rk_of p hAN hBAS hCYC (AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses.foxFibresAtTorsionPoints_holds p)

end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
