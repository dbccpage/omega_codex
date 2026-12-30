import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Statements
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace MagnusFiltration

def TruncRel (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) :
    FreeAlgebra ℤ X → FreeAlgebra ℤ X → Prop :=
  fun a b => b = 0 ∧ ∃ (k : ℕ) (l : List X), n ≤ k + (l.map wt).sum ∧
    a = (p : FreeAlgebra ℤ X) ^ k * (l.map (FreeAlgebra.ι ℤ)).prod

abbrev Trunc (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) : Type := RingQuot (TruncRel p wt n)

def Trunc.X (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) (i : X) : Trunc p wt n :=
  RingQuot.mkRingHom (TruncRel p wt n) (FreeAlgebra.ι ℤ i)

def Step (p : ℕ) {X : Type} (wt : X → ℕ) {F : Type} [Group F] [TopologicalSpace F]
    (x : X → F) (n : ℕ) : Subgroup F :=
  ⨅ (φ : F →* (Trunc p wt n)ˣ) (_ : IsOpen (φ.ker : Set F))
    (_ : ∀ i, ((φ (x i) : (Trunc p wt n)ˣ) : Trunc p wt n) = 1 + Trunc.X p wt n i), φ.ker

def xw {p : ℕ} {F : Type} [Group F] (x : Bool → F) (z : W p) : F :=
  x true ^ z.1.val * x false ^ z.2.val

def Pin (p : ℕ) {F : Type} [Group F] [TopologicalSpace F] (x : Bool → F) {G : Type} [Group G]
    (α : G →* MulAut F) (a : G → ZMod p) (u : G → W p) : Prop :=
  ∀ g i, ∃ n : ℕ, (n : ZMod p) = a g ∧
    dev α g (x i) * (x i ^ (p * n) * (xw x (u g) * x i * (xw x (u g))⁻¹ * (x i)⁻¹))⁻¹ ∈
      Step p (fun _ => 1) x 3

def PicZeroTorsionFree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F]
    (x : Bool → F), IsPresented p F x ∅ →
    ∀ (G : Type) [Group G] (α : G →* MulAut F), (∀ g, Continuous (α g)) →
    ∀ (a : G → ZMod p) (u : G → W p),
    Pin p x α a u →
    (∀ u₀ a₀, ∃ g, u g = u₀ ∧ a g = a₀) →
    ∀ c : G → F, IsCocycle α c →
    (∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) → Covers α c p U) →
    (∃ f, ∀ g, tw α c f g = 1) ∨
    ∃ (N : ℕ) (l : ZMod p) (f : F), 2 ≤ N ∧ l ≠ 0 ∧ ∀ g, tw α c f g ∈ Step p (fun _ => 1) x N ∧
      ∀ ψ : F →* Multiplicative (ZMod (p ^ N)), IsOpen (ψ.ker : Set F) →
        Multiplicative.toAdd (ψ (tw α c f g)) = (p : ZMod (p ^ N)) ^ (N - 1) *
          (((l * (u g).1).val : ZMod (p ^ N)) * Multiplicative.toAdd (ψ (x true)) +
           ((l * (u g).2).val : ZMod (p ^ N)) * Multiplicative.toAdd (ψ (x false)))

def ScalarActionPinning : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F]
    (x : Bool → F), IsPresented p F x ∅ →
    ∀ (G : Type) [Group G] (α : G →* MulAut F), (∀ g, Continuous (α g)) →
    ∀ χ : G → ZMod (p ^ 2), (∀ g, ∃ k : ℕ, χ g = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) →
    (∀ g (ψ : F →* Multiplicative (ZMod (p ^ 2))), IsOpen (ψ.ker : Set F) → ∀ f,
      Multiplicative.toAdd (ψ (α g f)) = χ g * Multiplicative.toAdd (ψ f)) →
    ∃ (a : G → ZMod p) (u : G → W p), Pin p x α a u ∧
      (∀ g h, a (g * h) = a g + a h) ∧ (∀ g h, u (g * h) = u g + u h) ∧
      ∀ g, ∃ k : ℕ, χ g = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ∧ (k : ZMod p) = a g

def PinningUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F]
    (x : Bool → F), IsPresented p F x ∅ →
    ∀ (G : Type) [Group G] (α : G →* MulAut F) (a a' : G → ZMod p) (u u' : G → W p),
    Pin p x α a u → Pin p x α a' u' → a = a' ∧ u = u'

end MagnusFiltration
end PadicSections
