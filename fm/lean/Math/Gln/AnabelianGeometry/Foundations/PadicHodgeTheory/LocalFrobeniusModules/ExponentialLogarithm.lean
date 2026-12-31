import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def IsWittExponentialOf (u x : WittFractionField p P) : Prop :=
  u - 1 ∈ WittDigitsVanishBelow p 1 ∧ x ∈ WittDigitsVanishBelow p 1 ∧ ∀ k : ℕ, u ^ p ^ k - 1 - (p : WittFractionField p P) ^ k * x ∈ WittDigitsVanishBelow p (2 * k)

def ExponentialProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (p ≠ 2 → (∀ x : WittFractionField p P, x ∈ WittDigitsVanishBelow p 1 → ∃! u, IsWittExponentialOf p u x) ∧
    (∀ u : WittFractionField p P, u - 1 ∈ WittDigitsVanishBelow p 1 → ∃! x, IsWittExponentialOf p u x) ∧
    ∀ u x, IsWittExponentialOf p u x → IsWittExponentialOf p (fb p u) (fb p x) ∧ (∀ u' x', IsWittExponentialOf p u' x' → IsWittExponentialOf p (u * u') (x + x')) ∧
    (∀ n : ℤ, 1 ≤ n → x ∈ WittDigitsVanishBelow p n → u - 1 - x ∈ WittDigitsVanishBelow p (2 * n) ∧
      u - 1 - x - x ^ 2 / 2 ∈ WittDigitsVanishBelow p (3 * n - 1)) ∧
    (∀ (θ : ℕ) (c : ℤ), 1 ≤ θ → (u - 1 ∈ GG p ι θ 0 c ↔ x ∈ GG p ι θ 0 c)) ∧
    ∀ ρ h : ℚ, 0 ≤ ρ → ρ ≤ 2 * h → (u - 1 ∈ RadiusValuationAtLeast p ι ρ h ↔ x ∈ RadiusValuationAtLeast p ι ρ h))

def CSb : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (p ≠ 2 → ∀ (f m θ : ℕ) (c : ℤ) b x, 1 ≤ m → 1 ≤ θ → m * (θ + 1) < f → 0 ≤ c →
    IsWittExponentialOf p b x → x ∈ RadiusValuationAtLeast p ι 0 (-1 / 2) ∩ GG p ι θ 0 c → ∀ i : ℕ, IsBoundedMultiplier p ι f m θ c (b ^ i))

def ShA : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (p ≠ 2 → ∀ (f : ℕ) (t : P) (c : ℚ), 1 ≤ f → ι t = HahnSeries.single 1 1 →
    ∃ k : ℤ, ∀ b₁ ∈ CohenRingOfLaurentField p ι t, dg p b₁ 0 = 1 →
      (∀ r : ℕ, ((-c * p ^ r : ℚ) : WithTop ℚ) ≤ vv ι (dg p b₁ r)) →
      ∃ b x y, IsWittExponentialOf p b x ∧ x ∈ RadiusValuationAtLeast p ι 0 (-1 / 2) ∩ GG p ι 1 0 k ∧ y - 1 ∈ WittDigitsVanishBelow p 1 ∧
        b₁ * (⇑(fb p))^[f] y = b * y)

end Loc
end G
end PadicSections
