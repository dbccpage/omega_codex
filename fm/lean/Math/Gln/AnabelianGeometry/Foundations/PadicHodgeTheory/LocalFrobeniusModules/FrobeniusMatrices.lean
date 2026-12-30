import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ConstantDescent
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.CyclicTuples
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SlopeVector

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (f : ℕ) [NeZero f]

def FrobeniusChainMatrix (A : ZMod f → M2 p P) (i : ZMod f) : M2 p P := A i * !![1, 0; 0, (p : WittFractionField p P)]

def IsFrobeniusStableLine (z : P) (A : ZMod f → M2 p P) (s b : CyclicWittTuple p f P) : Prop :=
  ∀ i, s i ∈ CohenRingOfLaurentField p ι z ∩ PP p ι ∧ b i ∈ CohenRingOfLaurentField p ι z ∩ PP p ι ∧ dg p (b i) 0 ≠ 0 ∧
    (FrobeniusChainMatrix p f A i).mulVec ![1, fb p (s (i - 1))] = b i • ![1, s i]

def FrobeniusMatrixStatementOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f), 3 < p → ι z = HahnSeries.single 1 1 → IsHasseWeightedFrobeniusForm p ι f z A w n i₀ →
    ∃ s b : CyclicWittTuple p f P, IsFrobeniusStableLine p ι f z A s b ∧ ∀ s' b' : WittFractionField p P,
      IsUnitRootLine p ι f z (fun j => A (-(j : ZMod f))) s' b' → b' = b2 p f b)

def IsTriangularFrobeniusFrame (A X : ZMod f → M2 p P) (b B : CyclicWittTuple p f P) (C : ℕ) : Prop :=
  ∀ i, b i ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι 0 (-(C : ℚ)) ∧ IsUnitWithoutZerosBeyondRadius p ι C (b i) ∧ B i ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι C (-(C : ℚ)) ∧
    (X i).det = 1 ∧ (∀ j k, X i j k ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι C (-(C : ℚ)) ∧ (X i - 1) j k ∈ WittDigitsVanishBelow p 1) ∧
    FrobeniusChainMatrix p f A i * (X (i - 1)).map (fb p) = X i * !![b i, 0; -(b i * B i), p * (A i).det / b i]

def FrobeniusMatrixStatementThree : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f), 3 < p → ι z = HahnSeries.single 1 1 → IsHasseWeightedFrobeniusForm p ι f z A w n i₀ →
    ∀ s b : CyclicWittTuple p f P, IsFrobeniusStableLine p ι f z A s b → ∃ (X : ZMod f → M2 p P) (y B : CyclicWittTuple p f P) (C : ℕ),
      (∀ i, y i - 1 ∈ WittDigitsVanishBelow p 1) ∧ IsTriangularFrobeniusFrame p ι f A X (fun i => b i * fb p (y (i - 1)) / y i) B C)

def IsTwistedSubstitution (z : P) (k : ℕ) (ξ : WittFractionField p P) (h : WittFractionField p P → WittFractionField p P) : Prop :=
  h (tm p z) = ξ ∧ (∀ c, HasConstantDigits₂ p ι c → h c = (⇑(fb p))^[k] c) ∧ ∀ x ∈ CohenRingOfLaurentField p ι z,
    (∀ y ∈ CohenRingOfLaurentField p ι z, h (x + y) = h x + h y ∧ h (x * y) = h x * h y) ∧ h x ∈ BaseLevelBoundedVectors p ι ∧
    ∀ (N : ℤ) (c : ℚ), x ∈ DeepDigitsBelow p ι N c → h x ∈ DeepDigitsBelow p ι N ((p : ℚ) ^ k * c)

def IsNearTeichmullerPower (z : P) (k : ℕ) (ξ : WittFractionField p P) : Prop :=
  ξ ∈ BaseLevelBoundedVectors p ι ∧ ξ / tm p z ^ p ^ k - 1 ∈ RadiusValuationAtLeast p ι 0 0 ∩ DeepDigitsBelow p ι 1 1

def IsEulerDerivation (z : P) (D : WittFractionField p P → WittFractionField p P) : Prop :=
  D (tm p z) = tm p z ∧ ∀ x ∈ CohenRingOfLaurentField p ι z, D x ∈ CohenRingOfLaurentField p ι z ∧ D (fb p x) = p * fb p (D x) ∧
    (∀ (N : ℤ) (c : ℚ), x ∈ DeepDigitsBelow p ι N c → D x ∈ DeepDigitsBelow p ι N c) ∧ (dg p (D x) 0 = 0 ↔ dg p x 0 ∈ LaurentFieldOfLevel p ι (-1)) ∧
    ∀ y ∈ CohenRingOfLaurentField p ι z, D (x + y) = D x + D y ∧ D (x * y) = x * D y + y * D x

def YDz : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ z : P, ι z = HahnSeries.single 1 1 → ∃ D, IsEulerDerivation p ι z D)

def SubB (z : P) (D : WittFractionField p P → WittFractionField p P) (H : ℕ → WittFractionField p P → WittFractionField p P → WittFractionField p P) : Prop :=
  ∀ k ξ, IsNearTeichmullerPower p ι z k ξ → IsTwistedSubstitution p ι z k ξ (H k ξ) ∧ (∀ h, IsTwistedSubstitution p ι z k ξ h → ∀ x ∈ CohenRingOfLaurentField p ι z, h x = H k ξ x) ∧
    (ξ ∈ CohenRingOfLaurentField p ι z → ∀ x ∈ CohenRingOfLaurentField p ι z, H k ξ x ∈ CohenRingOfLaurentField p ι z) ∧ ∀ (ξ' : WittFractionField p P) (c : ℚ), IsNearTeichmullerPower p ι z k ξ' → ∀ x ∈ CohenRingOfLaurentField p ι z ∩ RadiusValuationAtLeast p ι 0 c,
      ∃ r ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι 0 ((p : ℚ) ^ k * c),
        H k ξ' x = H k ξ x + (ξ' / ξ - 1) * H k ξ (D x) + (ξ' / ξ - 1) ^ 2 * r

def Sub : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (z : P) (D : WittFractionField p P → WittFractionField p P), ι z = HahnSeries.single 1 1 → IsEulerDerivation p ι z D →
    ∃ H : ℕ → WittFractionField p P → WittFractionField p P → WittFractionField p P, SubB p ι z D H)

def IsNearDiagonalMatrixFamily (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (D : WittFractionField p P → WittFractionField p P)
    (N : ZMod f → M2 p P) (ε : ℚ) : Prop :=
  0 < ε ∧ ∀ i, dg p (N i 0 1) 0 ≠ 0 ∧
    (∀ j k, N i j k ∈ CohenRingOfLaurentField p ι z ∧
      N i j k - Matrix.diagonal (fun l => ((w i l : ℚ) : WittFractionField p P)) j k ∈ RadiusValuationAtLeast p ι 0 (w i k - w i j + ε)) ∧
    (A i).map D + N i * A i = A i * !![p * fb p (N (i - 1) 0 0), fb p (N (i - 1) 0 1);
      p ^ 2 * fb p (N (i - 1) 1 0), p * fb p (N (i - 1) 1 1)]

def ConnectionKodairaSpencer : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f) (D : WittFractionField p P → WittFractionField p P), ι z = HahnSeries.single 1 1 → IsHasseWeightedFrobeniusForm p ι f z A w n i₀ → IsEulerDerivation p ι z D →
    ∃ (N : ZMod f → M2 p P) (ε : ℚ), IsNearDiagonalMatrixFamily p ι f z A w D N ε)

def CongruentPointTransport : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f), 3 < p → ι z = HahnSeries.single 1 1 → IsHasseWeightedFrobeniusForm p ι f z A w n i₀ →
    ∀ (D : WittFractionField p P → WittFractionField p P) (N : ZMod f → M2 p P) (ε : ℚ) (H : ℕ → WittFractionField p P → WittFractionField p P → WittFractionField p P),
      IsEulerDerivation p ι z D → IsNearDiagonalMatrixFamily p ι f z A w D N ε → SubB p ι z D H →
      ∃ Θ : ZMod f → ℕ → WittFractionField p P → WittFractionField p P → M2 p P, ∀ (i : ZMod f) (k : ℕ) (ξ ξ' : WittFractionField p P) (j e : ℕ) (c : ℚ),
        IsNearTeichmullerPower p ι z k ξ → IsNearTeichmullerPower p ι z k ξ' → 1 ≤ j → 0 ≤ c → ξ' / ξ - 1 ∈ GG p ι 1 j e ∩ RadiusValuationAtLeast p ι 0 c →
        Θ i k ξ ξ' * (FrobeniusChainMatrix p f A i).map (H k ξ') = (FrobeniusChainMatrix p f A i).map (H k ξ) * Θ (i - 1) (k + 1) (ξ ^ p) (ξ' ^ p) ∧
        (Θ i k ξ ξ').map (fb p) = Θ i (k + 1) (fb p ξ) (fb p ξ') ∧
        (∀ ξ'', IsNearTeichmullerPower p ι z k ξ'' → ξ'' / ξ' - 1 ∈ WittDigitsVanishBelow p 1 → Θ i k ξ ξ' * Θ i k ξ' ξ'' = Θ i k ξ ξ'') ∧
        ∀ l m, (ξ ∈ CohenRingOfLaurentField p ι z → ξ' ∈ CohenRingOfLaurentField p ι z → Θ i k ξ ξ' l m ∈ CohenRingOfLaurentField p ι z) ∧
          (Θ i k ξ ξ' - 1) l m ∈ GG p ι 1 j e ∩ RadiusValuationAtLeast p ι 0 (c + (p : ℚ) ^ k * (w i m - w i l)) ∧
          (Θ i k ξ ξ' - 1) l m - (ξ' / ξ - 1) * H k ξ (N i l m) ∈ WittDigitsVanishBelow p (j + 1) ∧
          ∀ (ξ₁ ξ₁' : WittFractionField p P) (c' : ℚ), IsNearTeichmullerPower p ι z k ξ₁ → IsNearTeichmullerPower p ι z k ξ₁' → ξ₁' / ξ₁ - 1 ∈ WittDigitsVanishBelow p 1 → 0 ≤ c' →
            ξ₁ / ξ - 1 ∈ RadiusValuationAtLeast p ι 0 c' → ξ₁' / ξ' - 1 ∈ RadiusValuationAtLeast p ι 0 c' →
            (Θ i k ξ₁ ξ₁' - Θ i k ξ ξ') l m ∈ RadiusValuationAtLeast p ι 0 (c' + (p : ℚ) ^ k * (w i m - w i l)))

end Loc
end G
end PadicSections
