import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstructions.NewtonMethod
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.ClassicalDuality
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ArtinGalois.Newton
section
open ArtinSoluble ArtinSoluble.PoitouTate₃
structure NumberFieldLevel (p : ℕ) (U : Subgroup GQ) {ι : Type} (v : ι → QPlace) : Prop where
  isOpen : IsOpen (U : Set GQ)
  inj : ∀ i j, ∀ g ∈ U, g • v i = v j → i = j
  over_p : ∀ w : QPlace, w.char = p → ∃ i, ∃ g ∈ U, g • v i = w
def InvEx : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ inv, IsInvSystem p inv ∧
  ∀ (U : Subgroup GQ) (ι : Type) [Fintype ι] (v : ι → QPlace), NumberFieldLevel p U v →
    GlobalDuality (ratCyclotomicCharacter p) U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) fun i => inv U (v i)
def ShaTwoAnnihilatorDuality : Prop := ∀ (p : ℕ) [Fact p.Prime] (M M' A : Type) [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  (ρ : GQ → M →+ M) (ρ' : GQ → M' →+ M') (B : M →+ M' →+ A) (U : Subgroup GQ) (ι : Type) [Fintype ι] (v : ι → QPlace) (β : ℕ),
  p ≠ 2 → NumberFieldLevel p U v → IsDual (ratCyclotomicCharacter p) U ρ ρ' B → Triv ρ (InertiaOutsidePlaces U v) →
  (∀ h' ∈ SelmerCocycles₃ ρ' U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Finset.univ, OneCoboundary ρ' U (β • h')) →
  ∀ c : GQ → GQ → M, PoitouTate₃.Z2 ρ U c → IsRightInvariantTwoCochainOn U (InertiaOutsidePlaces U v) c → (∀ i, IsContinuousCoboundary2 ρ ((v i).D ⊓ U) c) →
    ∃ u, PoitouTate₃.IsContinuousCochain1 u ∧ IsRightInvariantOneCochainOn U (InertiaOutsidePlaces U v) u ∧ ∀ a ∈ U, ∀ b ∈ U, β • c a b = PoitouTate₃.d1 ρ u a b
end
open CharactersWithLocalConditions AutomorphyLiftingStatement
def ForallTamePoitouTateData (C : ∀ (p β : ℕ) (F : Fld) (X : Type) [AddCommGroup X] (a : G → X →+ X) (ι : Type) (Q : FrobeniusTameData ι)
    (E : ι → AddSubgroup X), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m β : ℕ) (F : Fld) (X : Type) [AddCommGroup X] [Finite X]
  (a : G → X →+ X) (ι : Type) [Finite ι] (Q : FrobeniusTameData ι) (E : ι → AddSubgroup X), p ≠ 2 → FiniteDimensional ℚ F →
  (∀ x : X, p ^ m • x = 0) → (∀ x, a 1 x = x) → (∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) →
  C1S F (fun P => (p : Zb) ∈ P) a → Q.Ok p m F → (∀ i, ∀ x ∈ E i, ∀ g ∈ loc F (Q.P i), a g x = x) →
  (∀ y, Z1d p m (Gal F) (fun g => a g) y → C1S F (fun P => (p : Zb) ∈ P) y → (∀ i, ∀ x ∈ E i, y (Q.φ i) x = 0) →
    B1d p m β (Gal F) (fun g => a g) y) → C p β F X a ι Q E
def PTa : Prop := ForallTamePoitouTateData fun p β F X _ a ι Q E =>
  ∀ c, Z2S F (Q.S p F) (fun g => a g) c → (∀ P : Ideal Zb, P.IsMaximal → Q.S p F P → B2 (loc F P) (fun g => a g) c) →
    ∃ z, C1S F (Q.S p F) z ∧ ∀ g ∈ Gal F, ∀ h ∈ Gal F, β • c g h = d1 (fun g => a g) z g h
def PTb : Prop := ForallTamePoitouTateData fun p β F X _ a ι Q E =>
  ∀ (V : Finset (Ideal Zb)) (zp : Ideal Zb → G → X) (zq : ι → G → X), PlP p F V →
    (∀ P ∈ V, Z1 (loc F P) (fun g => a g) (zp P) ∧ IsLocallyConstantOnSubgroup (loc F P) (zp P)) →
    (∀ i, Z1 (loc F (Q.P i)) (fun g => a g) (zq i) ∧ IsLocallyConstantOnSubgroup (loc F (Q.P i)) (zq i)) →
    ∃ z, Z1 (Gal F) (fun g => a g) z ∧ C1S F (Q.S p F) z ∧
      (∀ P ∈ V, ∃ x, ∀ g ∈ loc F P, z g - β • zp P g = a g x - x) ∧ ∀ i, z (Q.τ i) - β • zq i (Q.τ i) ∈ E i
def TameShaPartOfShaTwoDuality : Prop := ShaTwoAnnihilatorDuality → PTa
def TameReciprocityPartOfInvariants : Prop := InvEx → PTb
def TamePoitouTateOfParts : Prop := PTa → PTb → PTTame
end ArtinGalois.Newton
