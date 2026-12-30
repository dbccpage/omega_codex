import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.Statement
namespace AbsoluteGrothendieck.DeterminantFactorization
variable (p : ℕ) [Fact p.Prime]
def LubinTatePeriodCharactersSeriesForm : Prop := p ≠ 2 → AbsoluteGrothendieck.CyclotomicCharacterPeriods.LubinTatePeriods p → LubinTateCharacterWeights p
end AbsoluteGrothendieck.DeterminantFactorization
