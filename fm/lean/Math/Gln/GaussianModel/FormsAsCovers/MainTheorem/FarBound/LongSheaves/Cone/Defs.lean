import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.FibreTransport

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport Layers
open Grand.Limit (Divisors)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d}

def OnLong (F : Family X) (t : F.Tests) (W z b L : P → ℝ) (e a : ℝ) : Prop :=
  ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ T : ℕ, ∃ η > 0, ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (F.H i)⦄ ⦃m⦄ ⦃Z A : Deg (F.H i)⦄,
    Z.1 = (T + 1) • F.N i • x • z → A.1 = (T + 1) • F.N i • x • (z + b) → IsFine {F.N i • x • W⁺} (F.h i + A) E →
      size (F.h i) E ≤ m → (∀ θ ∈ Ioc η 1, thinAt (F.h i) θ E ≤ ω θ * m) → along (F.h i) Z E ≤ η * m →
      (∀ θ ∈ Ioc (0 : ℝ) 1, ∀ G : Deg (F.H i), G.1 = θ • F.N i • e⁻¹ • L → along (F.h i) G E ≤ (e * θ + η) * m) → |t i E.obj.chi| ≤ a * m

end FormsAsCovers.Summit.Far.Long
