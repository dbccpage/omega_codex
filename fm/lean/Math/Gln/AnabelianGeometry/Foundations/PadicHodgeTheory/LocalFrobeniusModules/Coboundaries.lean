import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.CyclicTuples
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ExponentialLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ApproximateEigenvector

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P))

def DigitValuationBoundedSet (l D c : ℚ) : Set (WittFractionField p P) :=
  {x | x ∈ WittDigitsVanishBelow p 0 ∧ ∀ r : ℕ, ((D / (p : ℚ) ^ r + c - l * r : ℚ) : WithTop ℚ) ≤ vv ι (dg p x r)}

def ShiftedFractionalLinearTuple (T : CyclicWittTuple p f P) : CyclicWittTuple p f P := vs p f β 1 (T / (1 + Y.B * T))

def cI (I : ℕ) : CyclicWittTuple p f P := ∑ i ∈ Finset.range I, ScaledFrobeniusIterate p f β Y.B i

def MoebiusDifference (I : ℕ) (T : CyclicWittTuple p f P) : CyclicWittTuple p f P :=
  ShiftedFractionalLinearTuple p f β Y T / (1 + cI p f β Y I * ShiftedFractionalLinearTuple p f β Y T) - T / (1 + cI p f β Y I * T)

def F0 (T : P → CyclicWittTuple p f P) : Prop := T 0 = 0 ∧
  ∀ (D D' : ℚ) (a a' : P), 4 * ((Y.C : ℚ) + 1) ≤ D → D ≤ D' → IsDeepLevelZero p ι D a → IsDeepLevelZero p ι D' a' →
    (1 + Y.e a 3 + Y.e a 2 * T a) * ShiftedFractionalLinearTuple p f β Y (T a) = Y.e a 1 + (1 + Y.e a 0) * T a ∧
    ∀ i, T a i ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι (4 * ((Y.C : ℚ) + 1)) (2 * ((Y.C : ℚ) + 1)) ∧ T (a + a') i - T a i ∈ DigitValuationBoundedSet p ι (4 * ((Y.C : ℚ) + 1)) D' (-((Y.C : ℚ) + 1))

def DeepIsCoboundary : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) (N : ℤ) (ε : ℚ) (x : WittFractionField p P), 1 ≤ f → 0 < ε → x ∈ DeepDigitsBelow p ι N ε →
    CongruentModFrobeniusCoboundary p f N x 0 ∧ ∀ l : WittFractionField p P, x ∈ WittDigitsVanishBelow p 0 → 1 ≤ N → IsWittExponentialOf p ((1 + x) / tm p (dg p (1 + x) 0)) l → p ≠ 2 →
      CongruentModFrobeniusCoboundary p f N l 0)

def CoboundaryStatementOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)), Y.IsAdmissibleCyclicFrame p ι f β →
    ∃ T : P → CyclicWittTuple p f P, F0 p ι f β Y T)

def CoboundaryStatementTwo : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (T : P → CyclicWittTuple p f P), Y.IsAdmissibleCyclicFrame p ι f β →
    F0 p ι f β Y T → ∃ c : ℕ, ∀ (n I : ℕ), I + c * (Nat.log 2 n + 1) ≤ n →
    ∀ (D D' : ℚ) (a a' : P), (p : ℚ) ^ n ≤ D → D ≤ D' → IsDeepLevelZero p ι D a → IsDeepLevelZero p ι D' a' →
    (∀ i, MoebiusDifference p f β Y I (T a) i ∈ BaseLevelBoundedVectors p ι ∩ DeepDigitsBelow p ι (5 * (n : ℤ)) (3 / 4 * D) ∧
      ∀ r < 5 * n, ((D' / (p : ℚ) ^ r + D / 3 : ℚ) : WithTop ℚ) ≤
        vv ι (dg p (MoebiusDifference p f β Y I (T (a + a')) i - MoebiusDifference p f β Y I (T a) i - tm p (a' * Y.η i)) r)))

def CoboundaryStatementThree : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (T : P → CyclicWittTuple p f P), Y.IsAdmissibleCyclicFrame p ι f β →
    F0 p ι f β Y T → ∃ c : ℕ, ∀ (n I : ℕ), I + c * (Nat.log 2 n + 1) ≤ n →
    ∀ (D D' : ℚ) (a a' : P), (p : ℚ) ^ n ≤ D → D ≤ D' → IsDeepLevelZero p ι D a → IsDeepLevelZero p ι D' a' →
    (∀ G ∈ TT p ι f ((p : ℚ) ^ n / 2), G - MoebiusDifference p f β Y I (T a) ∈ TuplesWithEntriesIn p f (WittDigitsVanishBelow p (5 * (n : ℤ))) →
      ∃ σ, IsDeepVerschiebungFrame p ι f β Y n I a G σ ∧ ∀ J ≤ I, σ + T a / (1 + cI p f β Y J * T a) ∈ TuplesWithEntriesIn p f (WittDigitsVanishBelow p J)))

def CoboundaryFirstReduction : Prop := DD → CoboundaryStatementOne
def CoboundarySecondReduction : Prop := DD → CoboundaryStatementTwo
def CoboundaryThirdReduction : Prop := DD → ExponentialProperty → DeepIsCoboundary → CoboundaryStatementThree
def CoboundaryFinalReduction : Prop := DD → CoboundaryStatementOne → CoboundaryStatementTwo → CoboundaryStatementThree → ChangeOfFrameProperty

end Loc
end G
end PadicSections
