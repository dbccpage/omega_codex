import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂
def GeometricIsomorphismTheorem : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (α : X.P ≃ₜ* Y.P), p ≠ 2 → IsGaloisOrFiniteTower ℚ_[p] n X.L → IsGaloisOrFiniteTower ℚ_[p] n Y.L → ¬ IsAlgClosed X.L → ¬ IsAlgClosed Y.L →
  (∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) ∨ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 X.L ∨ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 Y.L → ∃! θ : X.T ≃+* Y.T, ∀ g x, θ (g x) = α g (θ x)
end ProPGrothendieck.CurvesOverTowers
