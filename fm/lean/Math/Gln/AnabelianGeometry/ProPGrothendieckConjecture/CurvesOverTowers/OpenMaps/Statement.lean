import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.GeometricRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.BoundedLocalDegrees

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
def HyperbolicCurveHomTheorem : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (φ : X.P →* Y.P), p ≠ 2 → Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L → Birational₂.IsGaloisOrFiniteTower ℚ_[p] n Y.L → ¬ IsAlgClosed Y.L → Og φ → ∃! θ : Y.T →+* X.T, ∀ g y, θ (φ g y) = g (θ y)
def OpenMapExamples : Prop := ∀ (p n : ℕ) [Fact p.Prime] (L : Type) [Field L], p ≠ 2 → Birational₂.IsGaloisOrFiniteTower ℚ_[p] n L → ∃ (X Y : HyperbolicCurve) (φ : X.P →* Y.P), Nonempty (L ≃+* X.L) ∧ Nonempty (L ≃+* Y.L) ∧ X.IsAffineCurve ∧ Og φ ∧ ∃ g ≠ (1 : X.P), X.FixesConstants₄ g ∧ φ g = 1
end ProPGrothendieck.CurvesOverTowers.K
