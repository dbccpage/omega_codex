import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.Basic
import Gln.GaussianModel.QuaternionForms.Foundations.Ring

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter FreeRing
open GaussianFoundations (Site)

structure Tuple (G : Type) : Type 1 where
  V : Values
  X : Mod (FreeRing G) V

variable {G : Type}

def polys (S : Set G) : Subring (FreeRing G) := .closure (of '' S)

variable (G) in
abbrev Formula := ∀ X : Tuple G, Submodule X.V.R X.X.M

def Formula.map (V : Formula G) (a : FreeRing G) : Formula G := fun X => (V X).map (X.X.act a)

def Formula.comap (V : Formula G) (a : FreeRing G) : Formula G := fun X => (V X).comap (X.X.act a)

inductive Made (S : Set G) : Formula G → Prop
  | bot : Made S ⊥
  | top : Made S ⊤
  | sup {U V} : Made S U → Made S V → Made S (U ⊔ V)
  | inf {U V} : Made S U → Made S V → Made S (U ⊓ V)
  | map {V a} : Made S V → a ∈ polys S → Made S (V.map a)
  | comap {V a} : Made S V → a ∈ polys S → Made S (V.comap a)

def share (𝒰 : Ultrafilter (Tuple G)) (V : Formula G) : ℝ := limUnder (𝒰 : Filter (Tuple G)) fun X => X.X.dim (V X) / X.X.len

def rank (𝒰 : Ultrafilter (Tuple G)) (a : FreeRing G) : ℝ := share 𝒰 (·.X.im a)

abbrev Gen (K J L I : Type) : Type := K ⊕ J ⊕ L × I

variable {K J L I A : Type}

def gens (S : Set K) (w : Prop) (T : Set (L × I)) : Set (Gen K J L I) := {x | x.elim (· ∈ S) (·.elim (fun _ => w) (· ∈ T))}

def subst (l : L) (x : A → I) : FreeRing (A ⊕ Gen K J L I) →+* FreeRing (Gen K J L I) := FreeRing.map (Sum.elim (fun a => .inr (.inr (l, x a))) id)

def piece (r : FreeRing (Gen K J L I) → ℝ) (o : A) (u d : FreeRing (A ⊕ Gen K J L I)) (l : L) (x : A → I) : ℝ :=
  r (subst l x u) - r (subst l x (u * (1 - d * of (.inl o))))

def Dominates (r : FreeRing (Gen K J L I) → ℝ) (o : A) (S : Set (Gen K J L I)) (l : L) (x x' : A → I) : Prop :=
  ∀ ⦃u d⦄, u ∈ polys {z | z.elim (fun _ => True) (· ∈ S)} → d ∈ polys {z | z.elim (fun _ => True) (· ∈ S)} → piece r o u d l x' ≤ piece r o u d l x

variable [OpField K]

structure IsWord {Ω : Type*} [Ring Ω] (ρ : FreeRing (Gen K J L I) →+* Ω) : Prop where
  hom : ∃ c : K →+* Ω, ∀ a, ρ (of (.inl a)) = c a
  const (a x) : Commute (ρ (of (.inl a))) (ρ (of (.inr x)))
  wild (j x) : Commute (ρ (of (.inr (.inl j)))) (ρ (of (.inr (.inr x))))
  copies {x y : L × I} : x.1 ≠ y.1 → Commute (ρ (of (.inr (.inr x)))) (ρ (of (.inr (.inr y))))

structure IsOrdered (𝒰 : Ultrafilter (Tuple (Gen K J ℕ I))) : Prop where
  word : ∀ᶠ X : Tuple (Gen K J ℕ I) in 𝒰, IsWord X.X.act ∧ 0 < X.X.len
  exact {m : ℕ} {S : Set Site} {V y} : Made (gens {a | Lies S a} True {x | x.1 < m}) V → y ∈ polys (gens {a | Lies Sᶜ a} False {x | m ≤ x.1}) →
    share 𝒰 (V ⊓ (·.X.im y)) ≤ share 𝒰 (V.map y)

abbrev letters (T : Set I) : Set (Gen K J L I) := gens .univ True {x | x.2 ∈ T}

structure IsOrderedIn (𝒰 : Ultrafilter (Tuple (Gen K J ℕ I))) (T : Set I) : Prop where
  word : ∀ᶠ X : Tuple (Gen K J ℕ I) in 𝒰, IsWord X.X.act ∧ 0 < X.X.len
  exact {m : ℕ} {S : Set Site} {V y} : Made (gens {a | Lies S a} True {x | x.1 < m}) V → y ∈ polys (gens {a | Lies Sᶜ a} False {x | m ≤ x.1}) →
    y ∈ polys (letters T) → share 𝒰 (V ⊓ (·.X.im y)) ≤ share 𝒰 (V.map y)

variable (K J) in
abbrev others (l : L) (T : Set (Fin 3)) : Set (Gen K J L (Fin 3 × A)) := gens .univ False {x | x.1 ≠ l ∧ x.2.1 ∈ T}

end FormsAsCovers.Summit.Far.Orders
