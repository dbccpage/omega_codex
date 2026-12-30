import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def HasDenominatorDvdPow (e : ℤ) (r : ℚ) : Prop := ∃ n : ℤ, r * (p : ℚ) ^ e = n

def IsCompletedPerfection : Prop := Finite κ ∧ ∀ x : HahnSeries ℚ κ, x ∈ ι.range ↔
  (∀ r ∈ x.support, ∃ e, HasDenominatorDvdPow p e r) ∧ ∀ N : ℚ, {r ∈ x.support | r < N}.Finite

def vv (x : P) : WithTop ℚ := (ι x).orderTop

def LaurentFieldOfLevel (e : ℤ) : Set P := {x | ∀ r ∈ (ι x).support, HasDenominatorDvdPow p e r}

abbrev WittFractionField (P : Type) [Field P] : Type := FractionRing (WittVector p P)

def tm (x : P) : WittFractionField p P := algebraMap (WittVector p P) _ (WittVector.teichmuller p x)

def fb : WittFractionField p P ≃+* WittFractionField p P := WittVector.FractionRing.frobenius p P

def Dgt (x : WittFractionField p P) (a : ℤ → P) : Prop := ∃ (m : ℕ) (w : WittVector p P),
  (p : WittFractionField p P) ^ m * x = algebraMap _ _ w ∧ (∀ r : ℕ, w.coeff r = a ((r : ℤ) - m) ^ p ^ r) ∧
  ∀ r : ℤ, r < -(m : ℤ) → a r = 0

def dg (x : WittFractionField p P) : ℤ → P := Classical.epsilon (Dgt p x)

def WittDigitsVanishBelow (r₀ : ℤ) : Set (WittFractionField p P) := {x | ∀ r < r₀, dg p x r = 0}

def RadiusValuationAtLeast (ρ c : ℚ) : Set (WittFractionField p P) := {x | ∀ r : ℤ, ((c - r * ρ : ℚ) : WithTop ℚ) ≤ vv ι (dg p x r)}

def DeepDigitsBelow (ν : ℤ) (D : ℚ) : Set (WittFractionField p P) := {x | ∀ r < ν, (D : WithTop ℚ) ≤ vv ι (dg p x r)}

def GG (θ : ℕ) (r₀ k : ℤ) : Set (WittFractionField p P) :=
  {x | x ∈ WittDigitsVanishBelow p r₀ ∧ ∀ r, dg p x r ∈ LaurentFieldOfLevel p ι (k + θ * (r - r₀))}

def IsUnitWithoutZerosBeyondRadius (ρ : ℚ) (b : WittFractionField p P) : Prop :=
  b ∈ WittDigitsVanishBelow p 0 ∧ ∃ c : ℚ, vv ι (dg p b 0) = (c : WithTop ℚ) ∧ b ∈ RadiusValuationAtLeast p ι ρ c

def IsClosedAddSubgroup (S : Set (WittFractionField p P)) : Prop := 0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) ∧
  ∀ x, (∀ n : ℤ, ∃ y ∈ S, x - y ∈ WittDigitsVanishBelow p n) → x ∈ S


def PEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [Finite κ] [CharP κ p],
  ∃ (P : Type) (_ : Field P) (_ : CharP P p) (_ : PerfectRing P p) (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι

def D1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ((∀ x : WittFractionField p P, (∀ a, Dgt p x a ↔ a = dg p x) ∧ ∀ r, dg p ((p : WittFractionField p P) * x) (r + 1) = dg p x r ∧
    dg p (fb p x) r = dg p x r ^ p ∧ (∀ c, dg p (tm p c * x) r = c * dg p x r) ∧
    (x ∈ WittDigitsVanishBelow p r → x - (p : WittFractionField p P) ^ r * tm p (dg p x r) ∈ WittDigitsVanishBelow p (r + 1)) ∧
    ∀ y, x - y ∈ WittDigitsVanishBelow p r ↔ ∀ s < r, dg p x s = dg p y s) ∧
  ∀ (r₀ : ℤ) (a : ℤ → P), (∀ r < r₀, a r = 0) → ∃! x : WittFractionField p P, dg p x = a)

def D2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ ρ c c' : ℚ, 0 ≤ ρ → (IsClosedAddSubgroup p (RadiusValuationAtLeast p ι ρ c) ∧
    (∀ x ∈ RadiusValuationAtLeast p ι ρ c, ∀ y ∈ RadiusValuationAtLeast p ι ρ c', x * y ∈ RadiusValuationAtLeast p ι ρ (c + c')) ∧ (∀ ν, IsClosedAddSubgroup p (DeepDigitsBelow p ι ν c)) ∧
    (∀ ν μ μ' : ℤ, ∀ x ∈ DeepDigitsBelow p ι (ν - μ') c ∩ WittDigitsVanishBelow p μ, ∀ y ∈ DeepDigitsBelow p ι (ν - μ) c' ∩ WittDigitsVanishBelow p μ',
      x * y ∈ DeepDigitsBelow p ι ν (c + c')) ∧
    ∀ b b', IsUnitWithoutZerosBeyondRadius p ι ρ b → IsUnitWithoutZerosBeyondRadius p ι ρ b' → IsUnitWithoutZerosBeyondRadius p ι ρ (b / b'))

def D3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (θ : ℕ) (r₀ r₁ k : ℤ), 1 ≤ θ → (IsClosedAddSubgroup p (GG p ι θ r₀ k) ∧
    (∀ x ∈ GG p ι θ r₀ k, (∀ y ∈ GG p ι θ r₁ k, x * y ∈ GG p ι θ (r₀ + r₁) k) ∧
      fb p x ∈ GG p ι θ r₀ (k - 1) ∧ (dg p x r₀ ≠ 0 → x⁻¹ ∈ GG p ι θ (-r₀) k)) ∧
    ∀ (f : ℕ) (N : ℤ) (y : WittFractionField p P), 1 ≤ f → y ∈ WittDigitsVanishBelow p r₀ →
      (∃ x ∈ GG p ι θ r₀ k, (⇑(fb p))^[f] y - y - x ∈ WittDigitsVanishBelow p N) → ∃ x ∈ GG p ι θ r₀ k, y - x ∈ WittDigitsVanishBelow p N)

def D4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (f : ℕ) (ρ : ℚ), 1 ≤ f → 0 < ρ → ∃ c : ℤ, ∀ b : WittFractionField p P, IsUnitWithoutZerosBeyondRadius p ι ρ b → ∃ u, IsUnitWithoutZerosBeyondRadius p ι ρ u ∧
    dg p u 0 = 1 ∧ b * (⇑(fb p))^[f] u / (u * tm p (dg p b 0)) ∈ RadiusValuationAtLeast p ι 0 (-1) ∧
    ∀ (θ : ℕ) (k : ℤ), 1 ≤ θ → b ∈ GG p ι θ 0 k → u ∈ GG p ι (θ + 1) 0 (k + c)

end Loc
end G
end PadicSections
