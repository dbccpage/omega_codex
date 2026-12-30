import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.Statement

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting
open MeasureTheory
noncomputable section

def Shift_Cut : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (s x x' t C : ℝ)
    (f : ℂ → E), s < x → x ≤ x' → x' < t → DifferentiableOn ℂ f (OpenVerticalStrip s t) →
    (∀ u : ℂ, x ≤ u.re → u.re ≤ x' → ‖f u‖ ≤ C / (1 + u.im ^ 2)) →
    ∫ y : ℝ, f (x + y * Complex.I) = ∫ y : ℝ, f (x' + y * Complex.I)
def Par_Cut : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (U : Set ℂ)
    (K : ℂ → ℝ → E), IsOpen U → (∀ y : ℝ, DifferentiableOn ℂ (fun z : ℂ => K z y) U) →
    (∀ z ∈ U, Continuous (K z)) →
    (∀ z0 ∈ U, ∃ (r : ℝ) (b : ℝ → ℝ), 0 < r ∧ Integrable b ∧ ∀ z ∈ Metric.ball z0 r, ∀ y : ℝ, ‖K z y‖ ≤ b y) →
    DifferentiableOn ℂ (fun z : ℂ => ∫ y : ℝ, K z y) U
def Tail_Cut : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (r r' ε : ℝ) (f : ℂ → E),
    0 < r → r < r' → 0 < ε → IsBoundedHolomorphicOn (Out r) f →
    ∃ (Q : ℂ → E) (k : ℕ), Differentiable ℂ Q ∧ ∀ u ∈ Out r', ‖(u ^ k)⁻¹ • Q u - f u‖ ≤ ε

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting
