import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

universe u v' w'

namespace PadicSections

def LinearDataOfWordData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (A : Type u) [Ring A] [Algebra (ZMod p) A] (X : Type)
    (D : WordData p A X), ∃ Λ : LinData p A, Λ.pr = D.pr ∧ Λ.Lie = D.Lie ∧
      (∀ z : W p, Λ.ι z = z.1 • D.l (D.x true) + z.2 • D.l (D.x false)) ∧
      ∀ z f, Λ.ad z f = Λ.ι z * f - f * Λ.ι z

def LeadingPartInjectiveLowers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type u) [AddCommGroup L] [Module (ZMod p) L] (Λ : LinData p L)
    (G : Type w') [Group G] (s : Shadow Λ G) (g : G),
    (s.u g ≠ 0 → ∀ n, 2 ≤ n → ∀ f ∈ Λ.Lie, Λ.le n (s.d g f) → Λ.le (n - 1) f) ∧
    (s.Test g → ∀ f ∈ Λ.Lie, s.d g f = 0 → f = 0)

def LinearLemmaFirstHalf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (L : Type u) [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (G : Type w') [Group G] (s : Shadow Λ G),
    (∀ u₀ a₀, ∃ g, s.u g = u₀ ∧ s.a g = a₀) →
    ∀ M : Submodule (ZMod p) L, M ≤ Λ.Lie → (∀ x, Λ.ι x ∈ M) → (∃ n, ∀ f ∈ M, Λ.le n f) →
    (∀ g h, ∀ f ∈ M, s.d (g * h) f = s.d g f + s.d h f) →
    ∀ θ : G → L, (∀ g h, θ (g * h) = θ g + θ h) → (∀ g, s.Test g → ∃ f ∈ M, θ g = s.d g f) →
    ∃ f ∈ M, ∃ μ : ZMod p, ∀ g, θ g = s.d g f + μ • Λ.ι (s.u g)

def LinearLemmaSecondHalf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (L : Type u) [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (G : Type w') [Group G] (s : Shadow Λ G) (b : G → ZMod p),
    (∀ g h, b (g * h) = b g + b h) →
    (∀ u₀ a₀ b₀, ∃ g, s.u g = u₀ ∧ s.a g = a₀ ∧ b g = b₀) →
    ∀ (ε : ℕ) (D : W p →ₗ[ZMod p] L), 1 ≤ ε → (∀ x, Λ.pr ε (D x) = D x) →
    (∃ x, x ≠ 0 ∧ ∀ (t : ZMod p), ∀ f ∈ Λ.Lie, D x ≠ t • Λ.ι x + Λ.ad x f) →
    ∀ M : Submodule (ZMod p) L, M ≤ Λ.Lie → (∀ x, Λ.ι x ∈ M) → (∃ n, ∀ f ∈ M, Λ.le n f) →
    (∀ g h, ∀ f ∈ M, s.d (g * h) f = s.d g f + s.d h f) →
    ∀ (θ : G → L) (κ : ZMod p), (∀ g h, θ (g * h) = θ g + θ h) →
    (∀ g, s.Test g → ∃ f ∈ M, θ g = s.d g f + (κ * (s.a g)⁻¹ * b g) • D (s.u g)) → κ = 0

def FirstOrderOneStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (L : Type u) [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (F : Type v') [Group F] (w : ℕ) (Φ : Filt Λ F w) (G : Type w') [Group G]
    (α : G →* MulAut F) (s : Shadow Λ G) (v : ℕ), 1 ≤ w → 1 ≤ v → s.Acts Φ α v →
    (∀ u₀ a₀, ∃ g, s.u g = u₀ ∧ s.a g = a₀) →
    ∀ c : G → F, IsCocycle α c → (∀ m, Covers α c p (Φ.S m)) →
    ∀ N, (∀ g, c g ∈ Φ.S N) → ∃ (f : F) (μ : ZMod p), (N < v + w → μ = 0) ∧
      ∀ g, tw α c f g ∈ Φ.S N ∧ Φ.σ N (tw α c f g) = μ • Λ.ι (s.u g)

def ConjugateModuloEveryStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (L : Type u) [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (F : Type v') [Group F] (w : ℕ) (Φ : Filt Λ F w) (G : Type w') [Group G]
    (α : G →* MulAut F) (s : Shadow Λ G) (v r : ℕ), 1 ≤ w → w ≤ v → 2 ≤ r → r ≤ v →
    s.Acts Φ α v → Nonempty (Fine s Φ α v r) →
    ∀ c : G → F, IsCocycle α c → (∀ m, Covers α c (p ^ r) (Φ.S m)) →
    (∀ g, c g ∈ Φ.S (2 * v + r)) → ∀ m, ∃ f, ∀ g, tw α c f g ∈ Φ.S m

def ConjugateOfConjugateModFiltration : Prop :=
  ∀ (F : Type v') [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (S : ℕ → Subgroup F), Antitone S → (∀ m, IsClosed (S m : Set F)) → (⨅ m, S m) = ⊥ →
    ∀ (G : Type w') [Group G] (α : G →* MulAut F), (∀ g, Continuous (α g)) →
    ∀ c : G → F, (∀ m, ∃ f, ∀ g, tw α c f g ∈ S m) → ∃ f, ∀ g, tw α c f g = 1

def ExtendFromFiniteIndex : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (L : Type u) [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (F : Type v') [Group F] (w : ℕ) (Φ : Filt Λ F w), (⨅ m, Φ.S m) = ⊥ →
    ∀ (Γ : Type w') [Group Γ] (α : Γ →* MulAut F) (G : Subgroup Γ) [G.FiniteIndex]
    (s : Shadow Λ G) (v : ℕ), 1 ≤ w → 2 ≤ v → s.Acts Φ (α.comp G.subtype) v → (∃ g, s.Test g) →
    ∀ c : Γ → F, IsCocycle α c → (∀ g ∈ G, c g = 1) → ∀ g, c g = 1

end PadicSections
