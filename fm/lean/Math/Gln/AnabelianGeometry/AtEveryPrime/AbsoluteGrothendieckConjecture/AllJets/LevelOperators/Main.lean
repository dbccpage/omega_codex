import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.OperatorsFromBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.LevelVanishing.DerivativeBound

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators

theorem twoOperatorsOfFiniteOrder_of_weightFacts_atEveryPrime (p : ℕ) [Fact p.Prime] (hTO : SenOperatorWeightFactsAtEveryPrime p) : TwoOperatorsStepAtEveryPrime p := fun _ c _ hS _ hl _ hV =>
  isFiniteOrderOperator_fallingFactorial_two_three_atEveryPrime c hTO hS hl hV fun n b j =>
    (LevelVanishing.norm_fallingFactorial_correctedDerivative_le_atEveryPrime (fun B c T h V hV => (hTO B c T h V hV).toTlA) hS hl hV n j b).imp fun _ h k f hf C' hb z _ =>
      h.2 k f hf C' hb z

end AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
