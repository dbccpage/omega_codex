import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField
namespace CyclicBaseChange
def QuadraticInductionTotallyComplex : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [IsTotallyComplex K'] [Algebra K K'],
  Module.finrank K K' = 2 → RamanujanSelberg.C1 K K'
end CyclicBaseChange
