import Gln.AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

set_option linter.unusedSectionVars false
open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization Five
noncomputable section
namespace ThetaUniformization.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev Act (L : Fld) (n : Type) := Gal L →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)

def ActsOnThetaCoordinates {L : Fld} (E : ℚ → Qb) (θ : RationalVectorPair n → Qb) (Φ : Act L n) : Prop :=
  ∀ τ (a a' : RationalVectorPair n), Φ τ a = a' → ∃ c : Qb, c ≠ 0 ∧ (fun b => τ.1 (thetaCoordinate₂ 4 E θ a b)) = c • thetaCoordinate₂ 4 E θ a'

end ThetaUniformization.K

end
