import Mathlib
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Limits Simplicial

variable (p : ℕ) [Fact p.Prime]

structure HomologyTheory where
  H : ℤ → SSet.{0} ⥤ ModuleCat.{0} ℤ_[p]
  finitary : ∀ i, PreservesFilteredColimits (H i)
  torsion : ∀ i X (x : (H i).obj X), ∃ a : ℕ, p ^ a • x = 0
  empty : ∀ i, Subsingleton ((H i).obj (⊥_ SSet))
  simplex : ∀ i n (f : Δ[n] ⟶ Δ[0]), IsIso ((H i).map f)
  δ : ∀ {A B C D : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f], IsPushout f g u v →
    ∀ i, (H (i + 1)).obj D ⟶ (H i).obj A
  δ_natural : ∀ {A B C D A' B' C' D' : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v)
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {u' : B' ⟶ D'} {v' : C' ⟶ D'} [Mono f'] (s' : IsPushout f' g' u' v')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D'), f ≫ b = a ≫ f' → g ≫ c = a ≫ g' → u ≫ d = b ≫ u' → v ≫ d = c ≫ v' →
    ∀ i, δ s i ≫ (H i).map a = (H (i + 1)).map d ≫ δ s' i
  exact₁ : ∀ {A B C D : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v) i x,
    (H i).map f x = 0 ∧ (H i).map g x = 0 ↔ ∃ w, δ s i w = x
  exact₂ : ∀ {A B C D : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f], IsPushout f g u v → ∀ i y z,
    (H i).map u y = (H i).map v z → ∃ x, (H i).map f x = y ∧ (H i).map g x = z
  exact₃ : ∀ {A B C D : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v) i w,
    δ s i w = 0 ↔ ∃ y z, (H (i + 1)).map u y + (H (i + 1)).map v z = w

def B (Γ : Type) [Group Γ] : SSet.{0} := nerve (SingleObj Γ)

def ClassifyingSpaceMap {G Γ : Type} [Group G] [Group Γ] (s : G →* Γ) : B G ⟶ B Γ := nerveMap s.toFunctor

abbrev Cyc (n : ℕ) := Multiplicative (ZMod (p ^ (n + 1)))

def proper (n d : ℕ) : (B (Cyc p n)).Subcomplex := ((B (Cyc p n)).skeleton d).preimage (ClassifyingSpaceMap (powMonoidHom (p ^ n)))

variable {p}

def HomologyTheory.HasMark (h : HomologyTheory p) {Γ : Type} [Group Γ] {n : ℕ} (Ξ : (h.H 0).obj (B Γ) ⟶ (h.H 0).obj (B Γ))
    (s : Cyc p n →* Γ) (c : ℤ_[p]) : Prop :=
  ∃ d, ∀ x, ∃ y, Ξ ((h.H 0).map (ClassifyingSpaceMap s) x) = (h.H 0).map (ClassifyingSpaceMap s) (c • x + (h.H 0).map (proper p n d).ι y)

variable (p) in
structure Lifts (n : ℕ) (Γ : Type) [Group Γ] where
  τ : Γ
  s : ℕ → Cyc p n →* Γ
  gen : ∀ i, s i (.ofAdd 1) = τ ^ i * s 0 (.ofAdd 1)
  comm : ∀ x, Commute τ (s 0 x * τ * (s 0 x)⁻¹)

end ArtinAllFields.Tr
