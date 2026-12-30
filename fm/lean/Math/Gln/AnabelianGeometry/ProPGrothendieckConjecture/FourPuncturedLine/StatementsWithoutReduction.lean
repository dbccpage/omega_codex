import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.NonscalarStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CoveringStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ScalarConjugation

namespace ProPGrothendieck.FourPuncturedLine
def StatementsWithoutReductionTheory : Prop := (ExistsFunctionFieldModel ∧ P0 ∧ ScalarsOnManyMembers ∧ CuspMovingPairOnSlopeCharacters ∧ FiniteIndexPartNonscalar ∧ OpenSubgroupToKernel ∧ SmI) ∧ (A.A1 ∧ A.A2 ∧ A.A4 ∧ A.TT ∧ K.LiftsCommutingWithInvolution ∧ K.FibreKummerCovering ∧ K.KummerCoveringGroupStatement) ∧ ∀ (p : ℕ) [Fact p.Prime], (ExistsLocalCuspMovingPair p ∧ FrequentSlopeSolutions p ∧ RationalPointsAreMembers p) ∧ AlgebraicPointRationality p ∧ RationalPointSection p ∧ NearSectionsComparison p
end ProPGrothendieck.FourPuncturedLine
