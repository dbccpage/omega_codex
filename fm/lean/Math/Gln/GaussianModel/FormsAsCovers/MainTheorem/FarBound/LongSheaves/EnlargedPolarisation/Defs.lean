import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.DeepBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)

structure IsWider {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} (h g : Deg H) (c ε m : ℝ) (F : Y'.Cx H) (E : Y.Cx H) : Prop where
  thin ⦃θ : ℝ⦄ ⦃v : Deg H⦄ : θ ∈ Icc 0 1 → IsAmple (Y.all.rich H) v → Dom (Y.all.rich H) (θ • h) v →
    thin (injective Y' H) (h + g) (c⁻¹ • v) F ≤ c * (thin (injective Y H) h v E + θ * m) + ε * m

def Widens (d : ℕ) (K c : ℝ) : Prop := ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∃ ϖ, Tendsto ϖ (𝓝[>] 0) (𝓝 0) ∧ ∃ η > (0 : ℝ),
  ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H : (convex P).Convex⦄ ⦃h g k : Deg H⦄ ⦃D : Set _⦄ ⦃t : Test H⦄, X.IsBig H → IsAmple (X.self.all.rich H) h →
    IsConvex g.1 → IsConvex k.1 → IsConvex (K • h - k).1 → g.1 ≤ k → X.Pseudo ↑(g - k + η • h) → D.Finite → AreSmall X.self D (c⁻¹ • h) →
    (∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value t E| ≤ size h E) → ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m r⦄, 0 < m → 0 ≤ r → IsFine D h E → HasModulus h ω m E →
      (∀ ⦃Y' : X.Over⦄ ⦃F : Y'.Cx H⦄, IsFine D (h + g) F → HasModulus (h + g) ϖ (c * m) F → IsWider h g c ε m F E → |value t F| ≤ r) → |value t E| ≤ c * r + ε * m

end FormsAsCovers.Summit.Far.Long
