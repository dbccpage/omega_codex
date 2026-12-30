import Gln.GaussianModel.AllRanks.Ball.PositivePotentials
import Gln.GaussianModel.AllRanks.Ball.Radii

namespace Grand.Ball
open Filter Topology

structure Green (X : Type*) [Space X] extends Radii (Space.n X) where
  ω : ℝ → Meas X
  pos (r) : Pos (ω r)
  one (r) : ω r 1 = 1
  even (r) : rev (ω r) = ω r
  tendsto_bot : Weakly ω atBot (dirac 0)
  tendsto_top : Weakly ω atTop (dirac far)
  good {s t} : s ≤ t → Good (ω s - ω t)
  P_tor {s t} (φ u) : s ≤ t → P (ω s - ω t) φ (tor u) = ∫ v, φ (u + v) ∂green s t
  semi (s t) : ∃ r ≥ max s t, ω s ⊚ ω t = ω r
  dom : ∃ r, ∀ U ∈ 𝓝 (0 : X), ∀ ε > 0, ∀ᶠ s in atBot, ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x ∈ U, f x = 0) → ω s f ≤ ε * ω r f

end Grand.Ball
