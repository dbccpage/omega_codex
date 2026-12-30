import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂
def HyperbolicCurve.GeometricRankLe (X : HyperbolicCurve) (p m : ℕ) : Prop := {χ : Ge X.F →* Multiplicative (ZMod p) | IsOpen (χ.ker : Set (Ge X.F)) ∧ NuS X.F X.C Set.univ ≤ χ.ker}.encard ≤ p ^ m
def Og {X Y : HyperbolicCurve} (φ : X.P →* Y.P) : Prop := Continuous φ ∧ IsOpen (φ.range : Set Y.P) ∧ (∀ g : X.P, X.FixesConstants₄ g → Y.FixesConstants₄ (φ g)) ∧ ∀ᶠ h : Y.P in nhds 1, Y.FixesConstants₄ h → ∃ g : X.P, X.FixesConstants₄ g ∧ φ g = h
def CompleteSourceHomTheorem : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (φ : X.P →* Y.P), p ≠ 2 → IsGaloisOrFiniteTower ℚ_[p] n X.L → IsGaloisOrFiniteTower ℚ_[p] n Y.L → ¬ IsAlgClosed Y.L → ¬ X.IsAffineCurve → X.GeometricRankLe p p → Og φ →
  ∃! θ : Y.T →+* X.T, ∀ g y, θ (φ g y) = g (θ y)
end ProPGrothendieck.CurvesOverTowers
