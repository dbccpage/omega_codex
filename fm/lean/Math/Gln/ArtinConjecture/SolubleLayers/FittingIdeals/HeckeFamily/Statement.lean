import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs

namespace ArtinSoluble.R

open Polynomial IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (Y : Family D) (ρ : Det D.GK (ZMod p) Y.𝕋)

structure IsRho : Prop where
  cont : ∀ k, IsCont Y.𝕋 fun g => (ρ.poly g).coeff k
  level : ∀ g x : D.GK, (x : 𝔾 p) ∈ D.levelKer D.pR → ρ.poly (g * x) = ρ.poly g
  polarised : ∀ g, ρ.poly (D.cK g) = ρ.poly g⁻¹
  frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → ρ.poly φ = Y.H w

structure FamilyAxisAndDeterminant : Prop where
  axis : ρ.map Y.axis = .of Y.ind
  conj : ∀ γ (h : γ ∈ D.F), γ ∈ D.E.E → ∀ g, ρ.poly (D.conjGaloisGroupK γ h g) = ρ.poly g
  conj_dual : ∀ γ (h : γ ∈ D.F), γ ∉ D.E.E → ∀ g, ρ.poly (D.conjGaloisGroupK γ h g) = ρ.poly g⁻¹
  baseChange : ∀ (D' : Setting p) (Y' : Family D') (f : Y'.𝕋 →+* Y.𝕋) (h : Y.IsBaseChange Y' f)
    (ρ' : Det D'.GK (ZMod p) Y'.𝕋), IsRho Y' ρ' → ρ'.map f = ρ.comp (Subgroup.inclusion h.le)
  det : ∀ g, ρ.det g = Y.central g

def PolynomialAtMarkedPlaces : Prop :=
  ∀ w ∈ D.R, ∀ τ φ : D.GK, Marked.IsOver ⟨w, τ, φ⟩ D.K →
    ρ.poly φ = Y.Hplus ⟨w, τ, φ⟩ * Y.Hminus ⟨w, τ, φ⟩ ∧
    ∀ e : Y.𝕋[X], (Y.Hplus ⟨w, τ, φ⟩).reverse ∣ e → (Y.Hminus ⟨w, τ, φ⟩).reverse ∣ 1 - e →
      (∀ g, ρ.trace (g * τ) = ρ.trace g + (Y.δ ⟨w, τ, φ⟩ - 1) * e.sum fun k a => a * ρ.trace (g * φ ^ k)) ∧
      ∀ (R : Type) [CommRing R] (f : Y.𝕋 →+* R) (r : MatRep D.GK (ZMod p) R), ρ.map f = .of r → (ρ.map f).Irreducible →
        r τ = 1 + (f (Y.δ ⟨w, τ, φ⟩) - 1) • aeval (r φ) (e.map f)

def IsSelmerDet (E : ImagQuad p) (S : Set (Place p)) (Ξ : Iwasawa Y.𝕋 (Cl (D.K : Subgroup (𝔾 p)) S)) : Prop :=
  ∀ (A R : Type) [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
    (f : Iwasawa Y.𝕋 (Cl (D.K : Subgroup (𝔾 p)) S) →+* A) [IsLocalHom f] (r : MatRep D.GK (ZMod p) R) (χ : D.GK →* Rˣ),
    r.IsRep A S → (∀ x : D.GK, (x : 𝔾 p) ∈ D.N → r x = 1) →
    ρ.map ((algebraMap A R).comp (f.comp (algebraMap _ _))) = .of r →
    (∀ g, (χ g : R) = algebraMap A R (f (Y.twistChar S g))) →
    (r.twist χ).selmerDetIdeal A S (S \ E.P) = Ideal.span {algebraMap A R (f Ξ)}

def FamilyMainConjecture : Prop :=
  ∀ (star : Bool) (S : Set (Place p)), D.IsGoodModulus S → ∃ Ξ, IsSelmerDet Y ρ (if star then D.E.star else D.E) S Ξ ∧
    Associated (Y.Θ star S) (Iwasawa.mapCoeff _ (algebraMap Y.𝕋 Y.𝕋W) Ξ)

def ArtinianLocalPointsProperty : Prop :=
  ∀ (A κ : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A] [Algebra Y.𝕋 A] [Field κ] (π : A →+* κ) (j : Y.O →+* κ),
    Function.Surjective π → Function.Injective j → π.comp (algebraMap Y.𝕋 A) = j.comp Y.origin →
    ∃ r : MatRep D.GkF (ZMod p) A,
      r.map π = Y.seed.map j ∧ ρ.map (algebraMap Y.𝕋 A) = .of (r.res D.K_le_kF) ∧
      (∀ r' : MatRep D.GkF (ZMod p) A, r'.map π = Y.seed.map j → ρ.map (algebraMap Y.𝕋 A) = .of (r'.res D.K_le_kF) →
        ∃ P : Matrix (ZMod p) (ZMod p) A, IsUnit P ∧ P.map π = 1 ∧ ∀ g, r' g * P = P * r g) ∧
      r.IsRep Y.𝕋 D.pR ∧ (∀ x : D.GkF, (x : 𝔾 p) ∈ D.levelKer D.pR → r x = 1) ∧
      ∀ γ ∈ D.F, γ ∉ D.E.E → ∃ P : Matrix (ZMod p) (ZMod p) A, IsUnit P ∧
        ∀ g g' : D.GkF, (g' : 𝔾 p) = γ * g * γ⁻¹ → r g' * P = P * r.dual g

structure IrreducibleAndUniqueUpToConjugacy : Prop where
  irreducible_seed : ρ.IrreducibleAt ⊤ (RingHom.ker Y.origin)
  irreducible_𝔓 : ρ.IrreducibleAt D.cyclotomicCharacterK.ker Y.𝔓
  exists_rep : ∀ (R : Type) [CommRing R] [Algebra Y.𝕋 R] [Finite (MaximalSpectrum R)],
    (ρ.map (algebraMap Y.𝕋 R)).Irreducible →
    ∃ r : MatRep D.GK (ZMod p) R, ρ.map (algebraMap Y.𝕋 R) = .of r ∧ r.IsRep Y.𝕋 D.pR ∧
      (∀ x : D.GK, (x : 𝔾 p) ∈ D.levelKer D.pR → r x = 1) ∧
      ∀ r' : MatRep D.GK (ZMod p) R, ρ.map (algebraMap Y.𝕋 R) = .of r' → ∃ P, IsUnit P ∧ ∀ g, r' g * P = P * r g

structure Statement : Prop where
  existsUnique : ∃! ρ, IsRho Y ρ
  a : ∀ ρ, IsRho Y ρ → FamilyAxisAndDeterminant Y ρ
  b : ∀ ρ, IsRho Y ρ → PolynomialAtMarkedPlaces Y ρ
  c : ∀ ρ, IsRho Y ρ → FamilyMainConjecture Y ρ
  d : ∀ ρ, IsRho Y ρ → ArtinianLocalPointsProperty Y ρ
  e : ∀ ρ, IsRho Y ρ → IrreducibleAndUniqueUpToConjugacy Y ρ

def FixedPrimes : Prop :=
  ∀ ρ, IsRho Y ρ → ∀ w ∉ pPlaces p, w.IsFixed → ∀ φ : D.GK, w.IsFrob D.K φ →
    ∃ α β : ZMod p → AlgebraicClosure (FractionRing Y.𝕋),
      (Y.H w).map (algebraMap _ _) = ∏ i, (1 - C (α i) * X) ∧ (ρ.poly φ).map (algebraMap _ _) = ∏ i, (1 - C (β i) * X) ∧
      ∀ i, α i ^ (D.K1 : Subgroup (𝔾 p)).relIndex (w.D ⊓ D.K) = β i ^ (D.K1 : Subgroup (𝔾 p)).relIndex (w.D ⊓ D.K)

end ArtinSoluble.R
