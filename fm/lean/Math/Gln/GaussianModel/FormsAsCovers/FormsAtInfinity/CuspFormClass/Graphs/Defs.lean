import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Defs

namespace FormsAsCovers.Infinity.True

open Tests Filter Topology FormsAsCovers.Infinity.Norm Near.Arch

variable {P ι : Type} {Y : Space P} {n : ℕ} {F : Setup Y}

def Computes (m : ℕ) (A : ι → Norm.Atlas n F.toFibre) (τ V W D : P → ℝ) (ω : ι → Point n → Jet n) (ζ : ℕ → Tests.Poly P) : Prop :=
  ∀ L : ℕ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ U, IsFinite F τ U → (∀ᶠ p in U, F.z p ≤ V p ∧ W p ≤ L * F.z p) →
    ((∀ k, (A k).Escapes F.z U) → F.cls (F.near F.z U) (ζ j) = 0) ∧
    ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ (G : List (Term F (m + 1))) (w : _), (A k).Presents x G w ∧ (A k).JetLE x (m + 1) (ω k x - jet w x) ε ∧
      ∀ d : F.coords, F.z * d.1 =ᶠ[F.near F.z U] D → F.cls (F.near F.z U) (ζ j) = F.cls (F.near F.z U) (poly d G)

end FormsAsCovers.Infinity.True
