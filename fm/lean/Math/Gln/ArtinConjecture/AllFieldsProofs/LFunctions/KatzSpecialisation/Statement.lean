import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C.Spec
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing

def Omega : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ {K : LimitField p} {S : Set (Place p)} {W R : Type} [CommRing W]
    [Algebra ℤ_[p] W] [CommRing R] [CA.IsCNL R] [Algebra W R] (χ : K.toSubgroup →* Rˣ),
    (MatRep.ofChar χ).IsRep R S → (∀ g, (χ g : R) ^ 2 - 1 ∈ maximalIdeal R) →
    (∃ ω : K.toSubgroup →ₜ* ℤ_[p]ˣ, (∀ g, ω g ^ 2 = 1) ∧
      ∀ g, (χ g : R) - algebraMap W R (algebraMap ℤ_[p] W (ω g)) ∈ maximalIdeal R) ∧
    ∀ ω ω' : K.toSubgroup →ₜ* ℤ_[p]ˣ, (∀ g, ω g ^ 2 = 1) →
      (∀ g, (χ g : R) - algebraMap W R (algebraMap ℤ_[p] W (ω g)) ∈ maximalIdeal R) → (∀ g, ω' g ^ 2 = 1) →
      (∀ g, (χ g : R) - algebraMap W R (algebraMap ℤ_[p] W (ω' g)) ∈ maximalIdeal R) → UnrOut S ω ∧ ω = ω'

def Lift : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {W R : Type} [CommRing W] [Algebra ℤ_[p] W]
    [CommRing R] [CA.IsCNL R] [Algebra W R] (χ : K.toSubgroup →* Rˣ) (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ),
    (MatRep.ofChar χ).IsRep R S → (∀ g, ω g ^ 2 = 1) → UnrOut S ω →
    (∀ g, (χ g : R) - algebraMap W R (algebraMap ℤ_[p] W (ω g)) ∈ maximalIdeal R) →
    ∃ f : Iwasawa W (Cl K.toSubgroup S) →ₐ[W] R,
      ∀ g, f (of W (toCl _ S g)) * algebraMap W R (algebraMap ℤ_[p] W (ω g)) = χ g

def Local : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {W R : Type} [CommRing W] [CA.IsCNL W]
    [PComplete p W] [CommRing R] [CA.IsCNL R] [Algebra W R] [IsLocalHom (algebraMap W R)], IsLevel K S →
    ∀ f : Iwasawa W (Cl K.toSubgroup S) →ₐ[W] R, (∀ c, f (of W c) - 1 ∈ maximalIdeal R) → IsLocalHom f.toRingHom

def TwistRep : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {W : Type} [CommRing W] [CA.IsCNL W]
    [PComplete p W] [Algebra ℤ_[p] W] (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ), IsLevel K S → (∀ g, ω g ^ 2 = 1) →
    UnrOut S ω →
    ((MatRep.ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W (Iwasawa W (Cl K.toSubgroup S))).toMonoidHom).comp
      ((Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom))).IsRep (Iwasawa W (Cl K.toSubgroup S)) S

end ArtinAllFieldsProofs.C.Spec
