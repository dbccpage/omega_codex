import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.WeilLayerStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Frame

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights

open Filter Topology AnabelianReciprocityLaw

variable (p g : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Extension K)

structure Frame : Prop where
  surface : ProPGrothendieck.MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p X.Δ
  generators : ∃ a b : Fin g → X.Δ, ProPGrothendieck.IsProPSurfaceGroup p a b
  weights : ProPGrothendieck.MonodromyTensorLemmas.E.HasWeightsZeroOne₃ p X.Δ.subtype X.proj
  norms : ProPGrothendieck.MonodromyTensorLemmas.Kw p (MulAut.conjNormal : X.E →* MulAut X.Δ)
  cyclotomic : ∀ a b : Fin g → X.Δ, ProPGrothendieck.IsProPSurfaceGroup p a b → ∃ μ, ProPGrothendieck.MotivicMarkedExtensions.T1.K.ActsOnSecondHomologyBy₃ μ X.Δ.subtype X.proj a b ∧
    ∀ᶠ σ in 𝓝 1, μ σ = ProPGrothendieck.MeasureValuedCocycles.cy p K (AlgebraicClosure K) σ
  marked : Nonempty (Eigenforms.Weights.Marked p g X)

def WeilIsFramed : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), IsWeil p g X → Frame p g X

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights
