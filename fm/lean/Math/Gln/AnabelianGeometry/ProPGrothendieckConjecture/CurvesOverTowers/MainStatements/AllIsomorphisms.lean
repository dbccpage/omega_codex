import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂
def HyperbolicCurveIsomorphismTheorem : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (α : X.P ≃ₜ* Y.P), p ≠ 2 → IsGaloisOrFiniteTower ℚ_[p] n X.L → IsGaloisOrFiniteTower ℚ_[p] n Y.L → ¬ IsAlgClosed X.L → ¬ IsAlgClosed Y.L → ∃! θ : X.T ≃+* Y.T, ∀ g x, θ (g x) = α g (θ x)
end ProPGrothendieck.CurvesOverTowers
