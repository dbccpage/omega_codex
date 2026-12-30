import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra

noncomputable section
namespace ArtinSoluble.C
variable {p : ℕ} (W : Type) [CommRing W] (E : ImagQuad p) (K : Subgroup (𝔾 p)) (T : Set (Place p))

def universalChar : K →* (Iwasawa W (Cl K T))ˣ := (Iwasawa.univChar W _).comp (toCl K T).toMonoidHom

@[simp] theorem coe_universalChar (g : K) : (universalChar W K T g : Iwasawa W (Cl K T)) = Iwasawa.of W (toCl K T g) := rfl

def xi : Iwasawa W (Cl K T) := (MatRep.ofChar (universalChar W K T)).SelmerDeterminant (Iwasawa W (Cl K T)) E T

def xiTw (ω : K →* Wˣ) : Iwasawa W (Cl K T) :=
  ((MatRep.ofChar (universalChar W K T)).twist ((Units.map (algebraMap W _).toMonoidHom).comp ω)).SelmerDeterminant (Iwasawa W (Cl K T)) E T

def nPrimes : ℕ := (Place.prime K '' T).ncard

def Indep (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (g h : G) : Prop :=
  ∃ l m : G →ₜ* Multiplicative ℤ_[p], l g ≠ 1 ∧ m g = 1 ∧ m h ≠ 1

structure Ample [Fact p.Prime] : Prop where
  level : IsLevel K T
  reach : ∀ S, IsLevel K S → S ⊂ T → ∃ w ∈ T \ S, ∃ (φ : K) (l : Cl K S →ₜ* Multiplicative ℤ_[p]),
    w.IsFrob K φ ∧ l (toCl K S φ) ≠ 1
  pair : ∀ w ∈ T, w ∈ pPlaces p ∨ w.IsDeep K → ∃ g h : K, ↑g ∈ w.D ∧ ↑h ∈ w.D ∧ Indep p (toCl K T g) (toCl K T h)

variable {K} {M : Type} [Monoid M]

def TrivOn (χ : K →* M) (D : Subgroup (𝔾 p)) : Prop := ∀ g : K, ↑g ∈ D → χ g = 1

def nTriv (χ : K →* M) : ℕ := nPrimes K {w ∈ T \ E.P | TrivOn χ w.D}

end ArtinSoluble.C
