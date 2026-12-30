import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ConstantDescent
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ExponentialLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SlopeVector

noncomputable section

namespace PadicSections
namespace G
namespace Loc

def TeichmullerPowerExpansion : Prop := ∀ (p n J : ℕ) [Fact p.Prime], ∃ a : ℕ → ℤ,
  (∀ m e, e ≤ n → ¬ p ^ (n - e) ∣ m → (p : ℤ) ^ (e + 1) ∣ a m) ∧
  (∀ j, a (p ^ n * j) ≡ (-1) ^ j * J.choose j [ZMOD p]) ∧
  ∀ (P : Type) [Field P] [CharP P p] [PerfectRing P p] (y : P),
    tm p (1 - y ^ p ^ n) ^ J - ∑ m ∈ Finset.range (J * p ^ n + 1), (a m : WittFractionField p P) * tm p y ^ m ∈ WittDigitsVanishBelow p (n + 1)

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def CongrModFrobeniusSubOneRegular (N : ℤ) (x y : WittFractionField p P) : Prop := ∃ u ∈ WittDigitsVanishBelow p 0 ∩ RadiusValuationAtLeast p ι 0 0, CongruentModFrobeniusCoboundary p 1 N x (y + u)

def TeichmullerPolynomialSum (h : ℕ → WittFractionField p P) (δ : ℕ) (y : P) : WittFractionField p P := ∑ J ∈ Finset.range (δ + 1), h J * tm p y ^ J

def IsReducedFormConductorBound (z : P) (θ C : ℕ) (x : WittFractionField p P) (h : ℕ → WittFractionField p P) : Prop :=
  (∀ J, HasConstantDigits₂ p ι (h J) ∧ (p ∣ J → h J = 0) ∧ ∀ r : ℕ, C * p ^ (θ * r) < J → h J ∈ WittDigitsVanishBelow p (r + 1)) ∧
  ∀ n : ℕ, CongrModFrobeniusSubOneRegular p ι (n + 1) x (TeichmullerPolynomialSum p h (C * p ^ (θ * n)) z⁻¹)

def ReducedNormalFormExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (z : P) (C : ℕ) (x : WittFractionField p P), z ∈ LaurentFieldOfLevel p ι 0 → vv ι z = 1 →
    (x ∈ GG p ι 1 0 0 ∩ RadiusValuationAtLeast p ι 0 (-(C : ℚ)) → ∃! h, IsReducedFormConductorBound p ι z 1 C x h) ∧
    ∀ (θ : ℕ) (h : ℕ → WittFractionField p P), 1 ≤ θ → IsReducedFormConductorBound p ι z θ C x h →
      ∃ y ∈ GG p ι θ 0 (Nat.clog p (2 * C + 1)) ∩ RadiusValuationAtLeast p ι 0 (-1 / 2), ∀ N : ℤ, CongruentModFrobeniusCoboundary p 1 N x y)

def CartierIterateIdentity : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (z z' : P) (C : ℕ) (x : WittFractionField p P) (h h' : ℕ → WittFractionField p P), z ∈ LaurentFieldOfLevel p ι 0 → vv ι z = 1 → z'⁻¹ = -1 - z⁻¹ →
    IsReducedFormConductorBound p ι z 1 C x h → IsReducedFormConductorBound p ι z' 1 C x h' → (∃ J, h J ≠ 0) →
    ∃ c : ℕ, ∀ s : ℕ, ∃ J, p ^ s ∣ J + 1 ∧ (h J ∉ WittDigitsVanishBelow p (s + c + 1) ∨ h' J ∉ WittDigitsVanishBelow p (s + c + 1)))

def CyclotomicSubfieldSpan : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (l b a n C c : ℕ) (z : P) (h : Bool → ℕ → WittFractionField p P), l.Prime → l ≠ p →
    Nat.card κ = p ^ orderOf (p : ZMod (l ^ b)) → 2 * p * (C * p ^ n) ^ 3 ≤ l ^ b → 1 ≤ C →
    (∀ i e, l ^ e ≤ C * p ^ n → p ^ i ≡ 1 [MOD l ^ (b - e)] → a ∣ i) →
    (∀ ν J, HasConstantDigits₂ p ι (h ν J) ∧ (⇑(fb p))^[a] (h ν J) = h ν J ∧ (p ∣ J → h ν J = 0) ∧
      ∀ r : ℕ, C * p ^ r < J → h ν J ∈ WittDigitsVanishBelow p (r + 1)) →
    z ∈ LaurentFieldOfLevel p ι 0 → vv ι z = 1 → ∀ (s j : ℕ) (ξ : P), ξ ^ p ^ a = ξ → j < p ^ s →
    (∃ ν J, p ^ s ∣ J + 1 ∧ h ν J ∉ WittDigitsVanishBelow p (s + c + 1)) → ∃ m : Bool × P × P →₀ ℤ,
      (∀ v ∈ m.support, v.2.1 ^ l ^ b = 1 ∧ v.2.2 ^ l ^ b = 1 ∧ v.2.2 ≠ 1) ∧
      CongrModFrobeniusSubOneRegular p ι (n + 1) ((p : WittFractionField p P) ^ (s + c) * tm p (ξ / z ^ j))
        (m.sum fun v k => (k : WittFractionField p P) * TeichmullerPolynomialSum p (h v.1) (C * p ^ n) ((1 - v.2.1 / z) / (v.2.2 - 1))))

def TeichmullerPowersProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f n₀ : ℕ) [NeZero f] (t : P) (A : ZMod f → M2 p P) (s b l : ZMod f → WittFractionField p P), p ≠ 2 →
    ι t = HahnSeries.single 1 1 →
    (∀ i, (∀ j k, A i j k ∈ CohenRingOfLaurentField p ι t ∩ RadiusValuationAtLeast p ι 0 0) ∧ vv ι (dg p (A i 0 0) 0) ≤ ((n₀ : ℚ) : WithTop ℚ) ∧
      s i ∈ CohenRingOfLaurentField p ι t ∧ (A i * !![1, 0; 0, (p : WittFractionField p P)]).mulVec ![1, fb p (s (i - 1))] = b i • ![1, s i] ∧
      IsWittExponentialOf p (b i / tm p (dg p (b i) 0)) (l i)) →
    ∀ i, ∀ k, HasConstantDigits₂ p ι k → ∃ h, IsReducedFormConductorBound p ι t 1 (6 * n₀) (k * l i) h)

end Loc
end G
end PadicSections
