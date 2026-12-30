import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CurveGroupAndCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ Topology
def LiesOverNearOne {X Y : HyperbolicCurve} (α : X.P → Y.P) (τ : X.kb ≃+* Y.kb) : Prop := ∀ᶠ g in 𝓝 (1 : X.P), ∀ (a b : X.kb) (x : X.T) (y : Y.T), (x : X.Ω) = a → (y : Y.Ω) = τ a → (g x : X.Ω) = b → (α g y : Y.Ω) = τ b
def MapOfConstants : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (α : X.P ≃ₜ* Y.P), p ≠ 2 → Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L → Birational₂.IsGaloisOrFiniteTower ℚ_[p] n Y.L → X.IsAffineCurve → HasTameConstantExtension p X.F → (∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) → ∃ τ, LiesOverNearOne α τ
def OfE : Prop := (TA → MapOfConstants) ∧ (MapOfConstants → AffineCurveIsomorphismTheorem) ∧ HyperellipticAffineCurveMembers
end ProPGrothendieck.CurvesOverTowers
