import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open ProPGrothendieck.CurvesOverTowers
def NoCommonZeroOnLevel : Prop := CurvesOverTowers.ForallCurvesWithCusps fun _ _ _ A => V.SecondAutomorphismAuxCondition A → ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ K.ProPQuotientKernel₂ A ≤ A₁.J ∧ ∀ A₂ k (d d₂ : Fin k → _), A₁.IsCoveringWithSameCusps A₂ → (∀ i, CurvesOverTowers.IsPointOnSheet A (d i) ∧ CurvesOverTowers.IsPointOnSheet A₂ (d₂ i) ∧ CurvesOverTowers.LiesOverPoint₃ A (d i) (d₂ i)) → ∃ b, V.IsResidueFree A₂ b ∧ ∀ i, ¬ CurvesOverTowers.FormVanishesToOrder A₂ b (d₂ i) 1
def ZerosAreSplit : Prop := CurvesOverTowers.ForallCurvesWithCusps fun p _ _ A => ∀ e r c, A.IsHyperbolic₂ → A.C4 → V.SecondAutomorphismAuxCondition A → A.RankCuspCondition r c → A.IsPadicClass p e → (∀ V ∈ A.C, ¬ A.Z0 V e) → ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ K.ProPQuotientKernel₂ A ≤ A₁.J ∧ ∀ A₂, A₁.IsCoveringWithSameCusps A₂ → ∃ b, V.IsResidueFree A₂ b ∧ ∃ d : Fin (r * A₂.J.relIndex A.J) → _, CurvesOverTowers.IsZeroFamilyOffCusps A₂ (Set.indicator A₂.J e + b) d
def N0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (k : ℕ) (c : Fin k → Y.Q) (N : OpenSubgroup Y.Q), ∃ O ≤ N, ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i g (y : O.toSubgroup), g * y.1 * g⁻¹ ∈ (Subgroup.zpowers (c i)).topologicalClosure → l y = 1 → y = 1
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
