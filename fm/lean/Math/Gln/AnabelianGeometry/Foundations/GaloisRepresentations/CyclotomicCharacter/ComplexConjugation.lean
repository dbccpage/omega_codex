import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Statements

namespace PadicSections
namespace G
open DenseFrobeniusPowers

def ExistsComplexConjugation : Prop := ∃ c : HE.GK ℚ, c * c = 1 ∧ ∀ (y : HE.Cl ℚ) (d : ℤ), d < 0 → y ^ 2 = (d : HE.Cl ℚ) → c y = -y
def OddPrimeRamifiesInQuadratic : Prop := ∀ (p : ℕ) (d : ℤ) (y : HE.Cl ℚ), p.Prime → p ≠ 2 → (p : ℤ) ∣ d → ¬ (p : ℤ) ^ 2 ∣ d → y ^ 2 = (d : HE.Cl ℚ) →
  ∃ (u : ValuationSubring (HE.Cl ℚ)) (i : HE.GK ℚ), u.valuation (p : HE.Cl ℚ) < 1 ∧ HE.InertAt i u ∧ i y = -y
def RealQuadraticCharUnramifiedOffTwo : Prop := ∀ χ : HE.GK ℚ →* Multiplicative (ZMod 2), IsOpen (χ.ker : Set (HE.GK ℚ)) → χ ≠ 1 → (∀ c : HE.GK ℚ, c * c = 1 → χ c = 1) →
  (∀ (p : ℕ) (u : ValuationSubring (HE.Cl ℚ)) (i : HE.GK ℚ), p.Prime → p ≠ 2 → u.valuation (p : HE.Cl ℚ) < 1 → HE.InertAt i u → χ i = 1) →
    ∀ (w : HE.Cl ℚ) (g : HE.GK ℚ), w ^ 2 = 2 → (χ g = 1 ↔ g w = w)
def RatZlExtensionUnique : Prop := ∀ (l : ℕ) [Fact l.Prime] (f f' : HE.GK ℚ →* Multiplicative ℤ_[l]), Continuous f → Continuous f' →
  ∃ a b : ℤ_[l], (a ≠ 0 ∨ b ≠ 0) ∧ ∀ g : HE.GK ℚ, a * (f g).toAdd = b * (f' g).toAdd
def NumberFieldWeightDetermination : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  Kal.CharactersDeterminedByWeight l (IsMarkedFrobenius S)
def RealQuadraticCharReduction : Prop := ExistsComplexConjugation → OddPrimeRamifiesInQuadratic → RealQuadraticCharUnramifiedOffTwo
def RatZlExtensionUniqueReduction : Prop := RatAbelianPGroupCharacterProperty → RealQuadraticCharUnramifiedOffTwo → RatZlExtensionUniqueOdd → RatZlExtensionUnique
def NumberFieldWeightDeterminationReduction : Prop := Kal.WeilWeightProperties → PadicLogProperties → SixExponentialsThreePrimes → RatZlExtensionUnique → GaloisGroupEmbedsInRatGalois → ExistsCyclotomicCharacter → DegreeOnePlacesDensity → NumberFieldWeightDetermination



end G
end PadicSections
