import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

open Matrix

namespace PadicSections

def ThmCPure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 4 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (Γ : Type) [Group Γ] (α : Γ →* MulAut F), (∀ γ, Continuous (α γ)) →
  ∀ (ab : F → (Fin g × Bool → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    (∀ γ f, ab (α γ f) = ρ γ *ᵥ ab f) →
  ∀ (e : Fin 3 → (Fin g × Bool → ℤ_[p])),
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) →
  ∀ (j : ℕ) (h : Fin 2 → Γ) (A : Fin 2 → Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    (∀ k, ∃ M, ρ (h k) = 1 + (p : ℤ_[p]) • M) →
    (∀ k n, 1 ≤ n → ∃ M, ρ (h k ^ p ^ n) = 1 + (p : ℤ_[p]) ^ n • A k + (p : ℤ_[p]) ^ (2 * n) • M) →
    (∀ u ∈ Submodule.span ℤ_[p] (Set.range e), A 0 *ᵥ u = 0 → u = 0) →
    (∃ u ∈ Submodule.span ℤ_[p] (Set.range e),
      LinearIndependent ℤ_[p] ![A 0 *ᵥ u, A 1 *ᵥ u]) →
    (∀ u ∈ Submodule.span ℤ_[p] (Set.range e), ∃ γ : Γ, ∃ t : F, ab t = (p : ℤ_[p]) ^ j • u ∧
      ∀ f, (t * f * t⁻¹)⁻¹ * α γ f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F)) →
  ∃ (G : Subgroup Γ) (F₀ V : Subgroup F) (r : ℕ),
    F₀.Normal ∧ IsOpen (F₀ : Set F) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ f ∈ F₀, φ f ∈ F₀) ∧ V.Normal ∧ IsOpen (V : Set F) ∧
    (∀ γ : Γ, (∀ f, f⁻¹ * α γ f ∈ V) → γ ∈ G) ∧
    ∀ c : G → F, IsCocycle (α.comp G.subtype) c → (∀ γ, c γ ∈ F₀) →
      (∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
        Covers (α.comp G.subtype) c (p ^ r) U) →
      ∃ f, ∀ γ, tw (α.comp G.subtype) c f γ = 1

end PadicSections
