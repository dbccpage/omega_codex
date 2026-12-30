import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Places

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives

structure Stage (L : Lin) [World L] [Sheaves L] [Places L] (Z : Flow) where
  Θ : Integers.Theta L
  F : Frobenii Θ.primes
  ground : SlidingFunctions.Ground Θ F
  E : SlidingFunctions.Extension Θ F Z
  absolute : Galois.IsClosure Θ.field E.field
  spread : GaloisCurveConstruction.Spread Θ Θ.primes
  saturated : GaloisCurveConstruction.Saturated L

namespace Stage
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} (S : Stage L Z)

abbrev T : SlidingFunctions.Tower S.Θ.primes Z := S.ground.tower S.E

structure HasClasses (q : Onto Z Z') (Λ : Local Z') : Prop where
  real (t) : q (Z.real t) = Z'.real t
  good : ∀ p ∈ Λ.good, ∀ u ∈ S.T.inertia p, q u = 1
  cls : ∀ p ∈ Λ.good, IsConj (q (S.T.cls p)) (Λ.cls p)

end Stage
end FiniteCoverTheory
