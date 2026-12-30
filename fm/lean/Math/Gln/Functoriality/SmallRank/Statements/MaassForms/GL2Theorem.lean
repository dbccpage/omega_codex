import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesisBundles
import Gln.Functoriality.SmallRank.Statements.MaassForms.RealPlace
namespace MaassForm.ExplicitHypotheses
structure CitedGL2Inputs (X : Model) : Prop where
  fin : GL2RationalHypotheses
  disc : ∀ v₀, GL2CuspidalDiscreteInnerProduct RatAsTotallyRealField.K {v₀}
  vol : ∀ v₀, GL2QuotientFiniteVolume RatAsTotallyRealField.K {v₀}
  sq : AutomorphicComparison.SquareIntegrableParameterBounded X.D.R
  real : RealVec X.D
def SelbergRamanujanOfGL2Inputs : Prop := ∀ X : Model, CitedHypotheses X → CitedGL2Inputs X → AssumedArguments X → Selberg ∧ Ramanujan
end MaassForm.ExplicitHypotheses
