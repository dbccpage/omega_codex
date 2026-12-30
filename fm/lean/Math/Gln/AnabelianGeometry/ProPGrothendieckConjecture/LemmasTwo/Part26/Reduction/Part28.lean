import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
def SubfieldAbsoluteValueCondition (L : IntermediateField (Qb p) F) (w : AbsoluteValue F ℝ) : Prop := IsNonarchimedean w ∧ (∀ c : Qb p, w (algebraMap _ F c) = ‖c‖) ∧ ∃ x ∈ L, ∀ c : Qb p, w (x - algebraMap _ F c) = max 1 ‖c‖
end
def FixedClassOrdersAtSpecialPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (L : IntermediateField (Qb p) F) v W s, Cv L ∅ → SubfieldAbsoluteValueCondition p L v → CurveTowers.G.IsSpecialFibrePoint₂ p v W → CurveTowers.G.IsParameterAt L W s → ∃ (c : Qb p) (J : Finset L), c ≠ 0 ∧ ‖c‖ < 1 ∧
  ∀ (θ : RingAut F) (σ : padicAbsGaloisGroup p) (n : ℕ) (a : ℤ) (e : Qb p), ∀ f ∈ L, ∀ g ∈ L, (∀ x, θ (algebraMap _ F x) = algebraMap _ F (σ x)) → (∀ z ∈ J, θ z = z) → θ f = f → n ≠ 0 → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ u ∈ L, V.valuation f = V.valuation u ^ n) →
    W.valuation (e • f * g ^ n) = W.valuation s ^ a → ∃ d, σ d = d ∧ ‖c‖ ^ a = ‖d‖ ^ n
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
