import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
def MoA : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] (Y : ClosedProPSurfaceGroup p) (M₁ M₂ : IntermediateField (Qb p) Ω) (h₁ : Ge M₁ →* Y.Q) (h₂ : Ge M₂ →* Y.Q),
  HyperbolicCurves.IsProPCurveGroup p ∅ h₁ → HyperbolicCurves.IsProPCurveGroup p ∅ h₂ →
  (∃ T : Finset Ω, ∀ s : RingAut Ω, (∀ z ∈ T, s z = z) → (∀ c : ℚ_[p], s (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) →
    ∃ d : Y.Q, ActsByRelation h₁ s fun y z => ActsByRelation h₂ s fun y' z' => y = y' → z = d * z' * d⁻¹) →
  ∃ θ : Ω ≃ₐ[Qb p] Ω, (∀ x, θ x ∈ M₁ ↔ x ∈ M₂) ∧ ∀ (u : Ge M₁) (u' : Ge M₂), (∀ x, u.1 (θ x) = θ (u'.1 x)) → h₁ u = h₂ u'
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
