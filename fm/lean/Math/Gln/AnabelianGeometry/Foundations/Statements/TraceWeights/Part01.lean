import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open GenusZeroSpecialisation Polynomial

def aq {k : Type} [Field k] (q : ℕ) (l : k) : ℤ :=
  (q : ℤ) - (Nat.card {P : k × k // P.1 ^ q = P.1 ∧ P.2 ^ q = P.2 ∧ P.2 ^ 2 = P.1 * (P.1 - 1) * (P.1 - l)} : ℤ)

def ForAllOddPrimePlaces (X : ℕ → ValuationSubring (HE.Cl ℚ) → Prop) : Prop :=
  ∀ (p : ℕ) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → p ≠ 2 → u.valuation (p : HE.Cl ℚ) < 1 → X p u

def TA : Prop := ForAllOddPrimePlaces fun p u => p % 36 = 1 → ∀ (y' : ClosureResidueField u) (Z : Set (ClosureResidueField u)) (K₀ : ℕ), y' ^ ((p - 1) / 2) = -1 →
  (∀ y ∈ Z, y ^ ((p - 1) / 2) = -1) →
  (∀ K, K₀ ≤ K → ∃ z z' : ClosureResidueField u, z ^ 2 ^ K ∈ Z ∧ z' ^ 2 ^ K = y' ∧
    aq (p ^ 2 ^ K) (z ^ 2) ^ 2 = aq (p ^ 2 ^ K) (z' ^ 2) ^ 2) → y' ∈ Z ∨ y'⁻¹ ∈ Z

def LegendreZetaTraceSequence : Prop := ForAllOddPrimePlaces fun p u => ∀ (m : ℕ) (l : ClosureResidueField u), 1 ≤ m → l ^ p ^ m = l → l ≠ 0 → l ≠ 1 →
  ∃ s : ℕ → ℤ, s 0 = 2 ∧ s 1 ^ 2 ≤ 4 * (p : ℤ) ^ m ∧ (∀ n, s (n + 2) = s 1 * s (n + 1) - (p : ℤ) ^ m * s n) ∧
    ∀ n, 1 ≤ n → s n = aq (p ^ (m * n)) l

def TeichmullerResidueProperties : Prop := ForAllOddPrimePlaces fun p u => IsAlgClosed (ClosureResidueField u) ∧ CharP (ClosureResidueField u) p ∧ (∀ c : ClosureResidueField u, ∃ n, 1 ≤ n ∧ c ^ p ^ n = c) ∧
  (∀ x : HE.Cl ℚ, (∀ r : ℕ, u.valuation x ≤ u.valuation ((p : HE.Cl ℚ) ^ r)) → x = 0) ∧
  (∀ x : HE.Cl ℚ, u.valuation x < 1 → ∃ j : ℕ, u.valuation (x ^ j) ≤ u.valuation (p : HE.Cl ℚ)) ∧
  ∀ n : ℕ, ¬ p ∣ n → Set.BijOn (resOr u) {x : HE.Cl ℚ | x ^ n = 1} {c : ClosureResidueField u | c ^ n = 1}

def fL : ℤ[X][X] := X * (X - 1) * (X - C X)

def LegendreHassePolynomial (p : ℕ) : ℤ[X] := (fL ^ ((p - 1) / 2)).coeff (p - 1)

def LegendrePowerCoefficient (p r m a b : ℕ) : ℤ[X] := (fL ^ ((p ^ m - 1) / 2 * p ^ r) * X ^ b).coeff (p ^ m * a)

def IsHassePowerModPrime (p : ℕ) (G : ℤ[X]) : Prop := ∃ N : ℕ, (p : ℤ[X]) ∣ G - LegendreHassePolynomial p ^ N ∧ G.natDegree ≤ (p - 1) / 2 * N

def ForallOddPrimeAndExponent (X : ℕ → ℕ → Prop) : Prop := ∀ p r : ℕ, p.Prime → p ≠ 2 → X p r

def D0 : Prop := ForallOddPrimeAndExponent fun p r => ∀ m m' a b, b ≤ 3 * p ^ r / 2 →
  (p : ℤ[X]) ^ (r + 1) ∣ LegendrePowerCoefficient p r (m + m') a b -
    ∑ c ∈ Finset.range (3 * p ^ r / 2 + 1), expand ℤ (p ^ m) (LegendrePowerCoefficient p r m' a c) * LegendrePowerCoefficient p r m c b

def D1 : Prop := ForallOddPrimeAndExponent fun p r => (LegendreHassePolynomial p).coeff 0 ^ 2 = 1 ∧ (LegendreHassePolynomial p).coeff ((p - 1) / 2) ^ 2 = 1 ∧
  (LegendreHassePolynomial p).natDegree = (p - 1) / 2 ∧ ∀ m, r < m → IsHassePowerModPrime p (LegendrePowerCoefficient p r m (3 * p ^ r / 2) (p ^ r)) ∧
    ∀ a a' b b', b ≤ 3 * p ^ r / 2 → b' ≤ 3 * p ^ r / 2 →
      (p : ℤ[X]) ∣ LegendrePowerCoefficient p r m a b * LegendrePowerCoefficient p r m a' b' - LegendrePowerCoefficient p r m a b' * LegendrePowerCoefficient p r m a' b

def D2 : Prop := ForallOddPrimeAndExponent fun p r => ∃ (G G' : ℤ[X]) (m₀ : ℕ), IsHassePowerModPrime p G ∧ IsHassePowerModPrime p G' ∧
  ∀ (R : Type) [CommRing R] (L : R) (m : ℕ), (p : R) ^ (r + 1) = 0 → m₀ ≤ m → L ^ p ^ m = L →
    IsUnit (aeval L (LegendreHassePolynomial p)) →
      aeval L (∑ c ∈ Finset.range (3 * p ^ r / 2 + 1), LegendrePowerCoefficient p r m c c) *
          ∏ i ∈ Finset.range m, aeval (L ^ p ^ i) G' = ∏ i ∈ Finset.range m, aeval (L ^ p ^ i) G

def D3 : Prop := ForAllOddPrimePlaces fun p u => ∀ (r m : ℕ) (L : HE.Cl ℚ), r < m → L ^ p ^ m = L →
  u.valuation ((aq (p ^ m) (resOr u L) : HE.Cl ℚ) -
      aeval L (∑ c ∈ Finset.range (3 * p ^ r / 2 + 1), LegendrePowerCoefficient p r m c c)) ≤
    u.valuation ((p : HE.Cl ℚ) ^ (r + 1))

def IsFrobeniusUnitRoot (u : ValuationSubring (HE.Cl ℚ)) (q : ℕ) (a : ℤ) (x : HE.Cl ℚ) : Prop :=
  x ^ 2 - (a : HE.Cl ℚ) * x + (q : HE.Cl ℚ) = 0 ∧ u.valuation x = 1

def D4 : Prop := ForAllOddPrimePlaces fun p u => ∀ r : ℕ, ∃ G G' : ℤ[X], IsHassePowerModPrime p G ∧ IsHassePowerModPrime p G' ∧
  ∀ (m : ℕ) (L : HE.Cl ℚ), 1 ≤ m → L ^ (p ^ m - 1) = 1 → L ≠ 1 → u.valuation (aeval L (LegendreHassePolynomial p)) = 1 →
    (∃ x, IsFrobeniusUnitRoot u (p ^ m) (aq (p ^ m) (resOr u L)) x) ∧
    ∀ x, IsFrobeniusUnitRoot u (p ^ m) (aq (p ^ m) (resOr u L)) x →
      u.valuation (x * ∏ i ∈ Finset.range m, aeval (L ^ p ^ i) G' -
          ∏ i ∈ Finset.range m, aeval (L ^ p ^ i) G) ≤ u.valuation ((p : HE.Cl ℚ) ^ (r + 1))

def RootProductEval (G : ℤ[X]) (e : ℕ) (Y : HE.Cl ℚ) : HE.Cl ℚ := ∏ᶠ Z ∈ {Z : HE.Cl ℚ | Z ^ e = Y}, aeval (Z ^ 2) G

def RootValuationStatement : Prop := ForAllOddPrimePlaces fun p u => ∃ N k₀ : ℕ, 1 ≤ N ∧
  (∀ (e : ℕ) (Z : HE.Cl ℚ), 2 ^ k₀ ∣ e → (Z ^ e) ^ ((p - 1) / 2) = -1 → u.valuation (aeval (Z ^ 2) (LegendreHassePolynomial p)) = 1) ∧
  ∀ (G : ℤ[X]) (r : ℕ), IsHassePowerModPrime p G → ∃ (r' : ℕ) (c : HE.Cl ℚ), u.valuation c = 1 ∧
    ∀ (e e' : ℕ) (Y : HE.Cl ℚ), 1 ≤ e → 1 ≤ e' → u.valuation Y = 1 → e ≡ e' [MOD (p ^ N - 1) * p ^ r'] →
      u.valuation (RootProductEval G e Y * c ^ e' - RootProductEval G e' Y * c ^ e) ≤ u.valuation ((p : HE.Cl ℚ) ^ r)

def ExponentCongruenceStatement : Prop := ∀ (p M K₀ : ℕ) (ι : Type) [Finite ι] (P : ι → ℕ → ℕ → Prop), p.Prime → p ≠ 2 → ¬ p ∣ M →
  (∀ y r, ∃ r', ∀ e e', e ≡ e' [MOD M * p ^ r'] → P y r e → P y r e') →
  (∀ K, K₀ ≤ K → ∃ y, ∀ r, P y r (2 ^ K)) →
    ∃ (y : ι) (s : ℕ), ∀ k₁, ∃ k, k₁ ≤ k ∧ ∀ e r, e ≡ 2 ^ k [MOD M * p ^ s] → P y r e

def A8 : Prop := ForAllOddPrimePlaces fun p u => ∀ (m : ℕ) (z : ClosureResidueField u), p ^ m % 4 = 1 → 1 ≤ m → z ^ (p ^ m - 1) = 1 → z ^ 2 ≠ 1 →
  (8 : ℤ) ∣ (p : ℤ) ^ m + 1 - aq (p ^ m) (z ^ 2)

def T2 : Prop := ForAllOddPrimePlaces fun p u => ∀ (m n c : ℕ) (a a' : Fin n → ℤ) (x x' : Fin n → HE.Cl ℚ), 1 ≤ m → 1 ≤ c →
  p ^ m % 8 = 1 →
  (∀ i, IsFrobeniusUnitRoot u (p ^ m) (a i) (x i) ∧ IsFrobeniusUnitRoot u (p ^ m) (a' i) (x' i) ∧ a i % 8 = 2 ∧ a' i % 8 = 2 ∧
    a i ^ 2 ≤ 4 * (p : ℤ) ^ m ∧ a' i ^ 2 ≤ 4 * (p : ℤ) ^ m) →
  (∏ i, x i) ^ c = (∏ i, x' i) ^ c → ∑ i, a i = ∑ i, a' i

def TraceSumOverRoots (u : ValuationSubring (HE.Cl ℚ)) (q e : ℕ) (Y : HE.Cl ℚ) : ℤ :=
  ∑ᶠ Z ∈ {Z : HE.Cl ℚ | Z ^ e = Y}, aq q (resOr u (Z ^ 2))

def TwoPowerExponentRelation (u : ValuationSubring (HE.Cl ℚ)) (p : ℕ) (Y Y' : HE.Cl ℚ) : Prop :=
  ∃ k M : ℕ, 2 ≤ k ∧ 1 ≤ M ∧ ∀ j e : ℕ,
    e * (p ^ 2 ^ k - 1) = 2 ^ k * ((p ^ 2 ^ k) ^ (2 * M * j + 1) - 1) →
      TraceSumOverRoots u ((p ^ 2 ^ k) ^ (2 * M * j + 1)) e Y = TraceSumOverRoots u ((p ^ 2 ^ k) ^ (2 * M * j + 1)) e Y'

def S1 : Prop := ForAllOddPrimePlaces fun p u => p % 36 = 1 → ∀ (y' : ClosureResidueField u) (Z : Set (ClosureResidueField u)) (K₀ : ℕ), y' ^ ((p - 1) / 2) = -1 →
  (∀ y ∈ Z, y ^ ((p - 1) / 2) = -1) →
  (∀ K, K₀ ≤ K → ∃ z z' : ClosureResidueField u, z ^ 2 ^ K ∈ Z ∧ z' ^ 2 ^ K = y' ∧
    aq (p ^ 2 ^ K) (z ^ 2) ^ 2 = aq (p ^ 2 ^ K) (z' ^ 2) ^ 2) →
  ∃ Y Y' : HE.Cl ℚ, Y ^ ((p - 1) / 2) = -1 ∧ Y' ^ ((p - 1) / 2) = -1 ∧ resOr u Y ∈ Z ∧ resOr u Y' = y' ∧
    TwoPowerExponentRelation u p Y Y'

open Classical in
def rq {k : Type} [Field k] (q : ℕ) (c : k) : ℤ := if c = 0 then 0 else if c ^ ((q - 1) / 2) = 1 then 1 else -1

def QuadraticJacobiSum (u : ValuationSubring (HE.Cl ℚ)) (q a : ℕ) : HE.Cl ℚ :=
  ∑ᶠ T ∈ {T : HE.Cl ℚ | T ^ (q - 1) = 1}, T⁻¹ ^ a * (rq q (1 - resOr u T) : HE.Cl ℚ)

def ForallPrimePowerOneModFour (X : ℕ → ValuationSubring (HE.Cl ℚ) → ℕ → ℕ → Prop) : Prop :=
  ForAllOddPrimePlaces fun p u => ∀ m q n : ℕ, 1 ≤ m → q = p ^ m → q = 2 * n + 1 → Even n → X p u q n

def TraceMellinTransformJacobiSum : Prop := ForallPrimePowerOneModFour fun _ u q _ => ∀ a : ℕ,
  ∑ᶠ L ∈ {L : HE.Cl ℚ | L ^ (q - 1) = 1}, L⁻¹ ^ a * (aq q (resOr u L) : HE.Cl ℚ) = -QuadraticJacobiSum u q a ^ 2

def HasseDavenportJacobiSum : Prop := ForallPrimePowerOneModFour fun _ u q n => ∀ a f e : ℕ, ¬ n ∣ a → Odd f → e * (q - 1) = q ^ f - 1 →
  QuadraticJacobiSum u (q ^ f) (a * e) = QuadraticJacobiSum u q a ^ f

def HasSmallDigits (p a : ℕ) : Prop := ∀ d ∈ Nat.digits p a, 2 * d < p

def JacobiSumUnitLucasCriterion : Prop := ForallPrimePowerOneModFour fun p u q n => ∀ a : ℕ, QuadraticJacobiSum u q a ∈ u ∧ (u.valuation (QuadraticJacobiSum u q a) = 1 ↔ HasSmallDigits p (a % (2 * n))) ∧
  QuadraticJacobiSum u q (p * a) = QuadraticJacobiSum u q a ∧ (∀ a', (a + a') % (2 * n) = n → QuadraticJacobiSum u q a' ^ 2 = QuadraticJacobiSum u q a ^ 2) ∧
  ∀ t : ℕ, t.Coprime (2 * n) → ∃ σ : HE.GK ℚ, ∀ a', σ (QuadraticJacobiSum u q a') = QuadraticJacobiSum u q (t * a')

def C4 : Prop := ∀ p k a₀ a : ℕ, p.Prime → p % 36 = 1 → 2 ≤ k → a₀ * (p ^ 2 - 1) = p ^ 2 ^ k - 1 →
  2 ^ (k - 1) ∣ a → a < p ^ 2 ^ k - 1 →
  (∀ t : ℕ, t.Coprime (p ^ 2 ^ k - 1) → (HasSmallDigits p (t * a % (p ^ 2 ^ k - 1)) ↔ HasSmallDigits p (t * a₀ % (p ^ 2 ^ k - 1)))) →
    ∃ g ∈ [1, p, (p ^ 2 - 1) / 2 - 1, (p ^ 2 - 1) / 2 - p], a = g * a₀

def S3 : Prop := ForAllOddPrimePlaces fun p u => p % 36 = 1 → ∀ Y Y' : HE.Cl ℚ, Y ^ ((p - 1) / 2) = -1 → Y' ^ ((p - 1) / 2) = -1 →
  TwoPowerExponentRelation u p Y Y' → Y' = Y ∨ Y' * Y = 1

def TraceWeightFifthImplication : Prop := D0 → D1 → D2
def TraceWeightSixthImplication : Prop := TeichmullerResidueProperties → D3
def TraceWeightSecondImplication : Prop := TeichmullerResidueProperties → A8
def TraceWeightSeventhImplication : Prop := TeichmullerResidueProperties → T2
def TraceWeightThirdImplication : Prop := TeichmullerResidueProperties → TraceMellinTransformJacobiSum
def HasseDavenportOfTeichmuller : Prop := TeichmullerResidueProperties → HasseDavenportJacobiSum
def LucasCriterionOfTeichmuller : Prop := TeichmullerResidueProperties → JacobiSumUnitLucasCriterion
def TraceWeightEighthImplication : Prop := TeichmullerResidueProperties → LegendreZetaTraceSequence → D2 → D3 → D4
def RootValuationOfTeichmuller : Prop := TeichmullerResidueProperties → D1 → RootValuationStatement
def LegendreZetaOfCoordinateFunctions : Prop := AuxiliaryStatementTwentyEight → TeichmullerResidueProperties → LegendreZetaTraceSequence
def TraceWeightNinthImplication : Prop := TeichmullerResidueProperties → LegendreZetaTraceSequence → D4 → RootValuationStatement → ExponentCongruenceStatement → A8 → T2 → S1
def TraceWeightFourthImplication : Prop := TeichmullerResidueProperties → TraceMellinTransformJacobiSum → HasseDavenportJacobiSum → JacobiSumUnitLucasCriterion → C4 → S3
def TraceWeightFinalImplication : Prop := TeichmullerResidueProperties → S1 → S3 → TA

end TwoAdicTraceWeights
end G
end PadicSections
