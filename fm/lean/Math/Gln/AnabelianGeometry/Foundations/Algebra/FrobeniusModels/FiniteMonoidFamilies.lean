import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace IdempotentCornerMaps

open TruncatedWittModel

def FFa {Sg : Type} {M : ℕ → Type} [∀ κ, Monoid (M κ)] (ph : ∀ κ, List Sg → M κ) (Sl : Set Sg)
    (g : ∀ κ, M κ) : Prop :=
  ∀ κ₀, ∃ u : List Sg, u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ ∀ κ ≤ κ₀, g κ = ph κ u

def FiniteMonoidFamilyStatement : Prop :=
  ∀ (Sg : Type) (M : ℕ → Type) [∀ κ, Monoid (M κ)] [∀ κ, Finite (M κ)] (ph : ∀ κ, List Sg → M κ),
    (∀ κ u v, ph κ (u ++ v) = ph κ v * ph κ u) → ∀ Sl : Set Sg,
    (∀ u : List Sg, u ≠ [] → (∀ d ∈ u, d ∈ Sl) → FFa ph Sl (fun κ => ph κ u)) ∧
    (∀ g g', FFa ph Sl g → FFa ph Sl g' → FFa ph Sl (fun κ => g κ * g' κ)) ∧
    (∀ s : ℕ → ∀ κ, M κ, (∀ n, FFa ph Sl (s n)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g, FFa ph Sl g ∧
      ∀ κ, ∀ᶠ n in Filter.atTop, s (φ n) κ = g κ) ∧
    ∀ g, FFa ph Sl g → ∃ e, FFa ph Sl e ∧ (∀ κ, e κ * e κ = e κ) ∧
      ∀ κ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → e κ = g κ ^ (Nat.factorial N)

def S0s : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (Md : Model W p Sg), Md.IsNonemptyWordModel →
    (∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ)) → ∀ (u : List Sg), u ≠ [] → ∀ κ,
    ∀ hst : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ((Md.ModelWordOperator κ u).restrict hst) ^ (Nat.factorial N) * ((Md.ModelWordOperator κ u).restrict hst) ^ (Nat.factorial N) =
        ((Md.ModelWordOperator κ u).restrict hst) ^ (Nat.factorial N) ∧
      (LinearMap.range (((Md.ModelWordOperator κ u).restrict hst) ^ (Nat.factorial N))).map (Md.L κ).subtype =
        StabOn (Md.ModelWordOperator κ u) (Md.L κ)

end IdempotentCornerMaps
end G
end PadicSections
