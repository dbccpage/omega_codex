import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes

namespace TorusPolarisation

open Five Height ThetaAlgebraization AnalyticThetaSeries.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def Acts {k : Type} [Field k] (E : ℚ → k) (θ : RationalVectorPair n → k) (g : k → k) (N : ℕ)
    (U : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n) : Prop :=
  (∀ l ∈ IntegralVectors₂ n, U l ∈ IntegralVectors₂ n) ∧ ∀ a, N • a ∈ IntegralVectors₂ n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ IntegralVectors₂ n → g (E (sy a b)) = E (sy (U a) (U b))

end

end TorusPolarisation
