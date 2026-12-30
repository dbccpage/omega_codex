import Gln.AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.TorsionAction

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def Lin (Ω : Matrix n n ℂ) (φ : RationalVectorPair n → RationalVectorPair n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, per Ω (re (φ a)) = N *ᵥ per Ω (re a)

end ConjugateThetaModels
