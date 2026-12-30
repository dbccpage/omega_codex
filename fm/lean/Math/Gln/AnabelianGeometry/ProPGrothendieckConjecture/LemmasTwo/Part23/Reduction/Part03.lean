import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
def ValuesMoveOnLevel {p : ℕ} [Fact p.Prime] {X : SenTheoryCharts.ClosedCurveField p} (A : CurvesOverTowers.CurveWithCusps X) (η : ℕ → SenTheoryCharts.Qb p) (e : X.Au → ℤ_[p]) (r : ℕ) : Prop := ∀ U (j : ℕ) e₁, A.IsCoveringWithSameCusps U → U.IsPadicClass p e₁ → Set.indicator U.J e = p ^ j • e₁ → V.ZeroValuesNotAffine U η e₁ (r * U.J.relIndex A.J)
def ValuesMoveOnDeeperLevels : Prop := CurvesOverTowers.ForallCurvesWithCusps fun p _ _ A => ∀ η e r (d : Fin r → _), CurvesOverTowers.IsCompatibleRootsOfUnity₃ 2 η → A.IsHyperbolic₂ → V.SecondAutomorphismAuxCondition A → CurvesOverTowers.IsZeroFamilyOffCusps A e d → (∀ V ∈ A.C, ¬ A.Z0 V e) → ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ CurvesOverTowers.K.ProPQuotientKernel₂ A ≤ A₁.J ∧ ∀ A₂, A₁.IsCoveringWithSameCusps A₂ → ∀ᶠ m in atTop, ∀ U e₁, A₂.IsCoveringWithSameCusps U → (∀ u, u ∈ U.J ↔ u ∈ A₂.J ∧ (p : ℤ_[p]) ^ m ∣ e u) →
  U.IsPadicClass p e₁ → Set.indicator U.J e = p ^ m • e₁ → ValuesMoveOnLevel U η e₁ (r * U.J.relIndex A.J)
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
