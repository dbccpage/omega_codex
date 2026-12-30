import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.CupPrimitive
import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

def HasJohnsonElement (p : ℕ) {E : Type} [Group E] [TopologicalSpace E] (Δ : Subgroup E) [Δ.Normal] : Prop :=
  ∃ e : E, (∀ (s : Δ →ₜ* Multiplicative (ZMod p)) x, s (MulAut.conjNormal e x) = s x) ∧
    ∃ (f : Δ →* FiniteHeisenberg p) (x : Δ), IsOpen (f.ker : Set Δ) ∧ f x = 1 ∧ f (MulAut.conjNormal e x) ≠ 1

def AsymmetricOfJohnsonElement : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G)
    (Φ : Extension (SurfaceGroup p g) G), 3 ≤ g → 4 * g - 1 ≤ p → Φ.LiesOver ρ →
    HasJohnsonElement p Φ.kernel → Φ.IsAsymmetric ρ

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
