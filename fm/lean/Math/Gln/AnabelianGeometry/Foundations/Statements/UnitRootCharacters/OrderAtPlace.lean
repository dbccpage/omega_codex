import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.ArtinStatement
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def Og (v : B.HPlace ka K) (x : K) (k : ℤ) : Prop := ∀ t, B.IsUnif v t → v.1.valuation x ≤ v.1.valuation t ^ k
def UnitIdelesOneModDivisor (f : B.HDiv ka K) : Subgroup (Ide ka K) := Subgroup.closure {x | IsUnitAtAllPlaces x ∧ ∀ v, Og v (ideleComponentFamily x v - 1) (f v)}
def IsHeckeCharacterModDivisor {R : Type} [CommMonoid R] (f : B.HDiv ka K) (ch : Ide ka K →* Rˣ) : Prop := 0 ≤ f ∧ (∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) ∧
  (∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → ch x = 1) ∧ ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1
def PrD {R : Type} [CommMonoid R] (f : B.HDiv ka K) (ch : Ide ka K →* Rˣ) : Prop := IsHeckeCharacterModDivisor f ch ∧ ∀ f', IsHeckeCharacterModDivisor f' ch → f ≤ f'
def GsD {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (EllAdicAlgClosure l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K)
    (ch : Ide ka K →* (EllAdicAlgClosure l)ˣ) (f : B.HDiv ka K) : EllAdicAlgClosure l :=
  ∑ᶠ u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0), (ch (piE pi (-K0 - f) * (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1) : EllAdicAlgClosure l) *
    ψ (om (onF f.support (piE pi (-K0 - f) * (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1)))
def ASd {R : Type} [CommMonoid R] (p : ℕ) (φ : K) (e : B.HDiv ka K) (y : HE.Cl K) (ζ : Rˣ) : Prop := 0 ≤ e ∧ e ≠ 0 ∧
  (∀ v, Og v φ (-e v) ∧ (0 < e v → ¬ (p : ℤ) ∣ e v ∧ ¬ Og v φ (1 - e v))) ∧ y ^ p - y = algebraMap K (HE.Cl K) φ ∧ IsPrimitiveRoot ζ p
def ASc {R : Type} [CommMonoid R] (p : ℕ) (e : B.HDiv ka K) (y : HE.Cl K) (ζ : Rˣ) (c₀ : Ide ka K →* Rˣ) : Prop := PrD (e + fD e.support) c₀ ∧ (∀ x, c₀ x ^ p = 1) ∧
  ∀ x, e x = 0 → ∀ g, IsFrobeniusOverPlace x g → ∀ n : ℕ, g y = y + n → ∀ u : Ide ka K, IsIdDiv u (Finsupp.single x 1) → (∀ v, v ≠ x → ideleComponentFamily u v = 1) → c₀ u = ζ ^ n
def ForAllAdditiveCharacterData (P : ∀ (l _ : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (_ : ℤ) (_ : B.HDiv ka K) (_ : (B.HPlace ka K → K) →ₗ[ka] ka)
    (_ : AddChar ka (EllAdicAlgClosure l)) (_ : B.HPlace ka K → Kˣ), Prop) : Prop := ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] g K0 om ψ pi, FunctionalEquationEnv g K0 om ψ pi → P l p ka K g K0 om ψ pi
def ArtinSchreierConstantExists : Prop := ForAllAdditiveCharacterData fun l p _ ka K _ _ _ _ _ _ _ _ => ∀ φ (e : B.HDiv ka K) y (ζ : (EllAdicAlgClosure l)ˣ), ASd p φ e y ζ → ∃ c₀, ASc p e y ζ c₀
def HeckeFunctionalEquation : Prop := ForAllAdditiveCharacterData fun l _ _ ka _ _ _ _ g K0 om ψ pi => ∀ f ch, PrD f ch → f ≠ 0 → ∀ j : ℤ, cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch f.support (2 * g - 2 + f.deg - j) =
  (Nat.card ka : EllAdicAlgClosure l) ^ (g - 1 - j) * GsD ψ om pi K0 ch⁻¹ f * cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch⁻¹ f.support j
def GaussSumProductFormula : Prop := ForAllAdditiveCharacterData fun l _ _ ka _ _ _ _ _ K0 om ψ pi => ∀ f ch, PrD f ch → GsD ψ om pi K0 ch f * GsD ψ om pi K0 ch⁻¹ f = (Nat.card ka : EllAdicAlgClosure l) ^ f.deg
def HeckeReciprocalRoots : Prop := ForAllAdditiveCharacterData fun l _ _ ka _ _ _ _ g K0 om ψ pi => ∀ f ch, PrD f ch → f ≠ 0 → ∃ Bp : Multiset (EllAdicAlgClosure l),
  (∀ m : ℕ, 1 ≤ m → tS pi f.support (fun _ => (1 : EllAdicAlgClosure l)) ch m = -ps Bp m ∧ tS pi f.support (fun _ => (1 : EllAdicAlgClosure l)) ch⁻¹ m = -ps (Bp.map fun b => (Nat.card ka : EllAdicAlgClosure l) / b) m) ∧
  (∀ b ∈ Bp, ‖b‖ = 1) ∧ (Bp.card : ℤ) = 2 * g - 2 + f.deg ∧ Bp.prod = (-1) ^ Bp.card * ((Nat.card ka : EllAdicAlgClosure l) ^ (g - 1) * GsD ψ om pi K0 ch⁻¹ f)
def ChainRingWildGaussSum : Prop := ∀ (A Ω : Type) [CommRing A] [IsLocalRing A] [Fintype A] [Field Ω] [CharZero Ω] (t : A) (a : ℕ) (χ : Aˣ →* Ωˣ) (ψ : AddChar A Ω),
  IsLocalRing.maximalIdeal A = Ideal.span {t} → t ^ a = 0 → 2 ≤ a → (Even a ∨ IsUnit (2 : A)) → (∃ x, ψ (t ^ (a - 1) * x) ≠ 1) →
  (∃ (u : Aˣ) (x : A), (u : A) = 1 + t ^ (a - 1) * x ∧ χ u ≠ 1) → ∃ k : ℕ, 0 < k ∧ (∑ u : Aˣ, (χ u : Ω) * ψ u) ^ (2 * k) = (Fintype.card A : Ω) ^ k
def IsArtinSchreierTimesTame (Zs : Set (ValuationSubring K)) (a : ℕ) {l : ℕ} [Fact l.Prime] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (EllAdicAlgClosure l)ˣ) : Prop :=
  ∃ (p : ℕ) (Z : Finset (B.HPlace ka K)) (φ : K) (y : HE.Cl K) (ζ : (EllAdicAlgClosure l)ˣ) (c₀ : Ide ka K →* (EllAdicAlgClosure l)ˣ), p.Prime ∧ l ≠ p ∧ CharP ka p ∧ Finite ka ∧ B.IsFunField ka K ∧
    (∀ v, v ∈ Zs ↔ ∃ x ∈ Z, x.1 = v) ∧ Z ⊆ M ∧ 3 ≤ Z.card ∧ Even a ∧ ASd p φ ((a - 1) • fD Z) y ζ ∧ ASc p ((a - 1) • fD Z) y ζ c₀ ∧ IsHecke (M \ Z) (ch / c₀)
def IsLevelOfConductorExponent (L : LevelLFunctionRoots.Lvl) (a : ℕ) : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K],
  (∀ f : Finset (B.HPlace ka K), L.fz f = fD f + (a - 1) • fD (f.filter fun x => x.1 ∈ L.Zs K)) ∧ ∀ (l : ℕ) [Fact l.Prime],
    (∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (EllAdicAlgClosure l)ˣ), L.H M ch ↔ IsArtinSchreierTimesTame (L.Zs K) a M ch) ∧
    ∀ (ψ : AddChar ka (EllAdicAlgClosure l)) om pi K0 ch (f : Finset (B.HPlace ka K)), L.gs ψ om pi K0 ch f = GsD ψ om pi K0 ch (L.fz f)
def ExistsLevelWithPlaces : Prop := ∀ (K : Type) [Field K] (Zs : Set (ValuationSubring K)) (a : ℕ), ∃ L : LevelLFunctionRoots.Lvl, IsLevelOfConductorExponent L a ∧ L.Zs K = Zs
def LevelCharacterConductor : Prop := ∀ (L : LevelLFunctionRoots.Lvl) (a l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (EllAdicAlgClosure l)ˣ),
  IsLevelOfConductorExponent L a → L.H M ch → PrD (L.fz (HeckeConductorPlaces M ch)) ch ∧ (L.fz (HeckeConductorPlaces M ch)).support = HeckeConductorPlaces M ch
def CFz : Prop := ∀ L a, IsLevelOfConductorExponent L a → @LevelLFunctionRoots.LevelHeckeToGaloisCharacter L
def HGz : Prop := ∀ L a, IsLevelOfConductorExponent L a → @LevelLFunctionRoots.HeckeLFunctionRoots L ∧ @LevelLFunctionRoots.LevelGaussSumInverseProduct L
def ArtinInducedRootsAtWildLevel : Prop := ∀ L a, IsLevelOfConductorExponent L a → @LevelLFunctionRoots.ArtinInducedLFunctionRoots L
def HeckeReciprocalRootsReduction : Prop := HeckeFunctionalEquation → GaussSumProductFormula → HeckeReciprocalRoots
def CFzOf : Prop := HeckeCharacterHasGaloisCharacter → CFz
def LevelConductorGaussSumImplication : Prop := LevelCharacterConductor → GaussSumProductFormula → HeckeReciprocalRoots → HGz
def ArtzOf : Prop := LevelCharacterConductor → ArtinSchreierConstantExists → ChainRingWildGaussSum → HeckeReciprocalRoots → BId → GaloisCharacterReciprocity → HeckeCharacterHasGaloisCharacter → ArtinInducedRootsAtWildLevel

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
