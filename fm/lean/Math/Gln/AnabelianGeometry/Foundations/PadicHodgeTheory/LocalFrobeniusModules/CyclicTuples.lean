import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ExponentialLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

abbrev CyclicWittTuple (f : ℕ) (P : Type) [Field P] : Type := ZMod f → WittFractionField p P

variable (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P)

def ph (w : ℤ) (x : CyclicWittTuple p f P) : CyclicWittTuple p f P := fun i => β i ^ w * fb p (x (i - 1))

def vs (w : ℤ) (x : CyclicWittTuple p f P) : CyclicWittTuple p f P := fun i => (p : WittFractionField p P) * (fb p).symm (x (i + 1) / β (i + 1) ^ w)

def TuplesWithEntriesIn (S : Set (WittFractionField p P)) : Set (CyclicWittTuple p f P) := {x | ∀ i, x i ∈ S}

def BaseLevelBoundedVectors : Set (WittFractionField p P) := GG p ι 1 0 0

def TT (v : ℚ) : Set (CyclicWittTuple p f P) := TuplesWithEntriesIn p f (RadiusValuationAtLeast p ι 0 v ∩ BaseLevelBoundedVectors p ι)

def b2 : WittFractionField p P := ((List.range f).map fun j => (⇑(fb p))^[j] (β (-(j : ZMod f)))).prod

def c0 (x : CyclicWittTuple p f P) : WittFractionField p P := ∑ j ∈ Finset.range f, (⇑(fb p))^[j] (x (-(j : ZMod f)))

def g0 (w : ℕ) (x : CyclicWittTuple p f P) : WittFractionField p P :=
  ∑ j ∈ Finset.range f, (p : WittFractionField p P)⁻¹ ^ (w * j) * (ph p f β w)^[j] x 0


def ScaledFrobeniusIterate (B : CyclicWittTuple p f P) (I : ℕ) : CyclicWittTuple p f P := (p : WittFractionField p P) ^ I • (ph p f β (-1))^[I] B

structure CyclicFrameData where
  C : ℕ
  B : CyclicWittTuple p f P
  η : ZMod f → P
  e : P → Fin 4 → CyclicWittTuple p f P
  cl : P → WittFractionField p P

variable (Y : CyclicFrameData p f (P := P))

def IsDeepLevelZero (D : ℚ) (a : P) : Prop := a ∈ LaurentFieldOfLevel p ι 0 ∧ (D : WithTop ℚ) ≤ vv ι a

def CyclicFrameData.IsAdmissibleCyclicFrame : Prop := 3 < p ∧
  (∀ i, β i ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι 0 (-(Y.C : ℚ)) ∧ IsUnitWithoutZerosBeyondRadius p ι (Y.C : ℚ) (β i) ∧
    vv ι (dg p (β i) 0) ≤ ((Y.C : ℚ) : WithTop ℚ) ∧ Y.B i ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι (Y.C : ℚ) (-(Y.C : ℚ)) ∧
    Y.η i ∈ LaurentFieldOfLevel p ι 0 ∧ vv ι (Y.η i) ≤ ((Y.C : ℚ) : WithTop ℚ) ∧ ((-(Y.C : ℚ) : ℚ) : WithTop ℚ) ≤ vv ι (Y.η i)) ∧
  Y.e 0 = 0 ∧
  (∀ (D D' : ℚ) (a a' : P), (Y.C : ℚ) ≤ D → D ≤ D' → IsDeepLevelZero p ι D a → IsDeepLevelZero p ι D' a' → ∀ i,
    (∀ k, Y.e (a + a') k i - Y.e a k i ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι (Y.C : ℚ) (D' - Y.C)) ∧
    ((D + D' - Y.C : ℚ) : WithTop ℚ) ≤ vv ι (dg p (Y.e (a + a') 1 i - Y.e a 1 i) 0 - a' * Y.η i)) ∧
  ∀ (a : P) (S u l : CyclicWittTuple p f P), IsDeepLevelZero p ι (2 * (Y.C : ℚ)) a → S ∈ TuplesWithEntriesIn p f (WittDigitsVanishBelow p 0) →
    u = (1 + Y.e a 3) * (1 - Y.B * S) + Y.e a 2 * S →
    u * vs p f β 1 S = Y.e a 1 * (1 - Y.B * S) + (1 + Y.e a 0) * S →
    (∀ i, 0 < vv ι (dg p (u i) 0 - 1) ∧ IsWittExponentialOf p (u i / tm p (dg p (u i) 0)) (l i)) →
    ∀ N : ℤ, CongruentModFrobeniusCoboundary p f N (Y.cl a) (c0 p f l)

def IsDeepVerschiebungFrame (n I : ℕ) (a : P) (G σ : CyclicWittTuple p f P) : Prop :=
  G ∈ TT p ι f ((p : ℚ) ^ n / 2) ∧ σ = G + vs p f β 1 σ ∧ σ ∈ TuplesWithEntriesIn p f (WittDigitsVanishBelow p 0) ∧
  ∃ τ ∈ TuplesWithEntriesIn p f (WittDigitsVanishBelow p 0), τ = ScaledFrobeniusIterate p f β Y.B I * σ ^ 2 + vs p f β 1 τ ∧
    CongruentModFrobeniusCoboundary p f (3 * (I : ℤ) - 1) (Y.cl a)
      (c0 p f (ScaledFrobeniusIterate p f β Y.B I * σ + ScaledFrobeniusIterate p f β Y.B I * τ - (ScaledFrobeniusIterate p f β Y.B I * σ) ^ 2 / 2))

def DeepVerschiebungDigitTuples (D D' : ℚ) (N : ℕ) : Set (CyclicWittTuple p f P) :=
  {x | x ∈ TT p ι f D ∧ ∀ i, ∀ r < N, ((D' / (p : ℚ) ^ r + D : ℚ) : WithTop ℚ) ≤ vv ι (dg p (x i) r)}

def IsTruncatedFrameFamily (c : ℕ) (G σ : ℕ → P → CyclicWittTuple p f P) : Prop :=
  ∀ n ≥ c, ∀ I : ℕ, I + c * (Nat.log 2 n + 1) = n →
    ∀ (D D' : ℚ) (a a' : P), (p : ℚ) ^ n ≤ D → D ≤ D' → IsDeepLevelZero p ι D a → IsDeepLevelZero p ι D' a' →
      IsDeepVerschiebungFrame p ι f β Y n I a (G n a) (σ n a) ∧ G n 0 = 0 ∧
      G n (a + a') - G n a - (fun i => tm p (a' * Y.η i)) ∈ DeepVerschiebungDigitTuples p ι f (D / 3) D' (5 * n) ∧
      ∀ m ≥ n, IsDeepLevelZero p ι ((p : ℚ) ^ m) a → ∀ i, σ m a i - σ n a i ∈ WittDigitsVanishBelow p ((I : ℤ) - c)

def ChangeOfFrameProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)), Y.IsAdmissibleCyclicFrame p ι f β →
    ∃ (c : ℕ) (G σ : ℕ → P → CyclicWittTuple p f P), IsTruncatedFrameFamily p ι f β Y c G σ)

end Loc
end G
end PadicSections
