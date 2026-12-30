import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.CosetSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.LocallyConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Construction

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem traceDistribution_exists_rational_of_operators (hD1 : D1_Cut p) (hD1j : WeightEndomorphismLevelIndependent p) (hC1 : C1_Cut p) (hHQ1 : PadicHomsFiniteDimensional p)
    (_hE1 : E1_Cut p) : T1_Cut p :=
  T1_of_cuts p (locallyConstantFactorsThroughCosets_holds p) (traceCosetSumFormula_of_restrict p hD1j hHQ1 (restrictInjectiveOntoInvariants_holds p) (weightCommutesConjAndRestrict_of_restrict p hD1 hC1 (restrictInjectiveOntoInvariants_holds p)))
    hD1 hC1

end
end AbsoluteGrothendieck.SecondMomentModules.T1
