import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev)

def pKer : Subgroup (𝔾 p) := sInf {U | IsGalPExt p F.G U ∧ UnramOutside F.G U S.set}

def FrobIs (w : Place p) (g : 𝔾 p) : Prop := w ∉ S ∧ ∃ φ, w.IsFrob F.G φ ∧ g⁻¹ * φ ∈ pKer S

def ramDeg (w : Place p) (F F' : Fld E) : ℕ := F'.G.relIndex (w.I ⊓ F.G)

def Purged (k : ℕ) (F₁ F₂ : Fld E) : Prop :=
  ∀ w ∈ S, w ∉ pPlaces p → w.Unram F₁.G F₂.G → w.Split F₁.G F₂.G ∨ p ^ k ∣ ramDeg w F F₁

inductive Layer (k : ℕ) : Fld E → Prop
  | refl : Layer k F
  | step {F₁ F₂ : Fld E} {ψ} : Layer k F₁ → F₁.IsStep F₂ ψ → Purged S k F₁ F₂ → Layer k F₂

theorem Layer.le {S : F.Lev} {k F'} (h : Layer S k F') : F' ≤ F := by
  induction h with
  | refl => exact le_rfl
  | step _ s _ ih => exact s.le.trans ih

structure IsThin (G₀ : Subgroup (𝔾 p)) (Z : Set (𝔾 p)) : Prop where
  galois : IsGalPExt p F.G G₀
  unram : UnramOutside F.G G₀ S.set
  witness : ∀ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ ↑g ∈ G₀ ∧ ↑g ∈ Z

def EffacesAtPlace (F : Fld E) (G₀ : Subgroup (𝔾 p)) (k : ℕ) (F' : Fld E) (w : Place p) : Prop :=
  (w ∈ pPlaces p → w.D ⊓ F'.G ≤ G₀) ∧ (w ∉ pPlaces p → p ^ k ∣ ramDeg w F F')

variable (γ : 𝔾 p → ℤ_[p])

def nonvanishingPlaces (F : Fld E) : Set (Place p) := {w | ∃ g ∈ w.D ⊓ F.G, γ g ≠ 0}

structure Keeps (F₁ F₂ : Fld E) : Prop where
  onto : ∃ g ∈ F₂.G, γ g = 1
  unram : UnramOutside F₁.G F₂.G (nonvanishingPlaces γ F₁)

def ActsFreely (F₁ F₂ : Fld E) : Prop :=
  ∃ T : F₂.Lev, T.IsDeep ∧ T.set ⊆ nonvanishingPlaces γ F₂ ∧ ∃ l ∈ T.homs ℤ_[p], ∃ s ∈ F₁.G,
    ∀ g h : F₂.G, ↑h = s * g * s⁻¹ → (p : ℤ_[p]) ∣ l h - l g - γ g

structure IsEnd (G₀ : Subgroup (𝔾 p)) (k : ℕ) (F' : Fld E) : Prop where
  cyclic : ∀ g ∈ F'.G, (p : ℤ_[p]) ^ k ∣ γ g → g ∈ G₀
  wild : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ F'.G, (p : ℤ_[p]) ^ k ∣ γ g
  inertia : ∀ w : Place p, ∀ g ∈ w.I ⊓ F'.G, (p : ℤ_[p]) ^ k ∣ γ g
  pow_dvd_ramDeg : ∀ w ∈ S, w ∉ pPlaces p → p ^ k ∣ ramDeg w F F'

inductive Descends (G₀ : Subgroup (𝔾 p)) (k : ℕ) : Fld E → Prop
  | done {F₁} : IsEnd S γ G₀ k F₁ → Descends G₀ k F₁
  | fan {F₁ : Fld E} (ψ : F₁.G → ZMod p) (F₂ : ZMod p → Fld E) :
      (∀ j, F₁.IsStep (F₂ j) fun g => ψ g - j * PadicInt.toZMod (γ g)) → (∀ j, Purged S k F₁ (F₂ j)) →
      (∀ j, Keeps γ F₁ (F₂ j)) → (∀ j, ActsFreely γ F₁ (F₂ j)) → (∀ j, Descends G₀ k (F₂ j)) → Descends G₀ k F₁

end ArtinAllFields.EisensteinLadder
