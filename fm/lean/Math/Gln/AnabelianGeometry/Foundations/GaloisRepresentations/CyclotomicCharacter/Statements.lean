import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice

noncomputable section

namespace PadicSections
namespace G

open Filter Topology DenseFrobeniusPowers

def OddPrimeWeightDetermination : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Kal.CharactersDeterminedByWeight l (IsMarkedFrobenius S)

def SixExponentialsThreePrimes : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (p n : Fin 3 → ℕ) (y a : Fin 3 → PadicAlgCl l) (s : PadicAlgCl l) (w : ℤ), Function.Injective p →
    (∀ i, (p i).Prime ∧ 1 ≤ n i ∧ IsLimitLogarithm l ((p i : PadicAlgCl l) ^ n i) (a i) ∧ IsLimitLogarithm l (y i) (s * a i) ∧ Kal.IsWeilNumberOfWeight (y i) (p i) (n i * w)) → 2 * s = w

def SixExponentialsThreePrimesReduction : Prop := Kal.WeilWeightProperties → PadicLogProperties → PadicSixExponentials → SixExponentialsThreePrimes

def OddPrimeWeightDeterminationReduction : Prop := Kal.WeilWeightProperties → PadicLogProperties → SixExponentialsThreePrimes → RatZlExtensionUniqueOdd → GaloisGroupEmbedsInRatGalois → ExistsCyclotomicCharacter → DegreeOnePlacesDensity → OddPrimeWeightDetermination

end G
end PadicSections
