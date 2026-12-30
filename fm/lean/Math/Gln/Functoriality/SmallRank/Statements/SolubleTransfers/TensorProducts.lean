import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
open NumberField
namespace SolubleTowers
def TensorAll : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K],
  SolubleClosure F K → Tensor F K
end SolubleTowers
