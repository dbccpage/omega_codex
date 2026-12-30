import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Square

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Seeds
open Submodule (span)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (S : B.Square)

structure IsCore {K : Type} [OpField K] [Consts K S.G] (j : K →ₒ X.F) (F₀ : Set X.F) : Prop where
  emb_eq (c) : emb K S.G c = S.y (j c)
  tight (c) : IsTight (X.self.embed (j c))
  subset : F₀ ∪ range (emb X.k X.F) ⊆ range j
  generates (R : Subring X.F) : IsClosed (R : Set X.F) → (∀ u : X.Fˣ, u.1 ∈ R → u⁻¹.1 ∈ R) → F₀ ∪ range (emb X.k X.F) ⊆ R → range j ⊆ R

namespace Slight

variable {S} (C : S.Slight)

def Clears (δ : ℝ) (D : P → ℝ) (g : Set S.G) : Prop := ∃ (σ τ : X.self.Fnˣ) (p : S.G → S.E), σ.1 ∈ allDegreeSections X ∧ τ.1 ∈ allDegreeSections X ∧
  (∀ f ∈ g, f ⫫ σ.1 ∧ p f ∈ AddSubmonoid.closure (image2 (twice S.x · * twice S.y ·) (secs X D) (secs X D))) ∧
  C.Exact δ ((fun f => twice S.x σ * S.embed f * twice S.y τ - p f) '' g)

def HasCertificates (K : Type) [OpField K] [Consts K S.G] (F₁ F₀ : Set X.F) (β : Set (X.F →ₒ X.F)) : Prop :=
  ∃ R, IsConvex R ∧ 0 ≤ R ∧ ∀ ν > (0 : ℝ), ∀ ε > 0, ∃ D, IsConvex D ∧ ∀ s ⊆ F₀, s.Finite → ∃ (n : ℕ) (h : ℕ → β), ∀ δ > 0, ∃ g : ℕ → Set S.G,
    (∀ i, (g i).Finite ∧ g i ⊆ span Kᵐᵒᵖ (S.x '' F₁)) ∧ 1 ∈ g 0 ∧ C.Is δ (g n) ∧ (∀ i < n, C.Clears δ D (g i)) ∧
    ∀ U ∈ X.systems (ν • R), C.Certifies K F₁ U ε δ n g fun i => (fun a => S.x a - S.y ((h i).1 a)) '' s

end Slight

end FormsAsCovers.Summit.Diagonal.Fibration.Square
