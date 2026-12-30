import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) {κ' P' : Type} [Field κ'] [Field P'] [CharP P' p] [PerfectRing P' p]
  (ι' : P' →+* HahnSeries ℚ κ') (f : ℕ)

def CongruentModFrobeniusCoboundary (N : ℤ) (x y : WittFractionField p P) : Prop := ∃ r, x - y - ((⇑(fb p))^[f] r - r) ∈ WittDigitsVanishBelow p N

def Ce (x y : WittFractionField p P) : Prop := ∀ N, CongruentModFrobeniusCoboundary p f N x y

def ScalesValuation (e : ℚ) (g : P →+* P') : Prop :=
  0 < e ∧ ∀ (x : P) (c : ℚ), (c : WithTop ℚ) ≤ vv ι x ↔ ((e * c : ℚ) : WithTop ℚ) ≤ vv ι' (g x)

def ActsOnDigits (g : P →+* P') (W : WittFractionField p P →+* WittFractionField p P') : Prop := ∀ x r, dg p (W x) r = g (dg p x r)

def HasSupportLevelBound (e : ℚ) (y : P) (A C : ℕ) : Prop := ∃ c : ℤ, ∀ n : ℕ, ∀ x ∈ (ι y).support,
  x ≤ e * (1 + (C : ℚ) * (p : ℚ) ^ n) → HasDenominatorDvdPow p ((A : ℤ) * n + c) x

def SwB (z : P) (β : WittFractionField p P) (n cn : ℕ) : Prop :=
  ∃ (T : Finset (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ → P), ∃ t₀ ∈ T, ∃ u ∈ RadiusValuationAtLeast p ι 0 0, t₀.2.1 * p ^ (n - t₀.1) = cn ∧
  (∀ t ∈ T, t.1 ≤ n ∧ ¬ p ∣ t.2.1 ∧ t.2.2 < f ∧ (ι (a t)).support = {0} ∧ t.2.1 * p ^ (n - t.1) ≤ cn ∧
    (2 * cn < 3 * (t.2.1 * p ^ (n - t.1)) → t.1 + t.2.2 ≡ t₀.1 + t₀.2.2 [MOD f])) ∧
  CongruentModFrobeniusCoboundary p f ((n : ℤ) + 1) β (u + ∑ t ∈ T, (p : WittFractionField p P) ^ t.1 * tm p (a t / z ^ (t.2.1 * p ^ t.2.2)))

def HasDominantPosition (z : P) (β : WittFractionField p P) (C : ℕ) : Prop := ∃ c : ℕ → ℕ, ∀ n ≥ C, 2 * c n ≤ c (n + 1) ∧
  p ^ n ≤ p ^ C * c n ∧ c n ≤ C * p ^ n ∧ SwB p ι f z β n (c n)

def HasConstantDigits (c : WittFractionField p P) : Prop := ∀ r, (ι (dg p c r)).support ⊆ {0}

def IsolatedMonomialCoeffVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f n C' J : ℕ) (s : ℤ) (S : Finset ℚ) (τ : ℚ → P) (c : ℚ → WittFractionField p P) (u β' : WittFractionField p P), 1 ≤ f →
    (∀ e ∈ S, ι (τ e) = HahnSeries.single e 1 ∧ HasConstantDigits p ι (c e)) → ¬ p ∣ J → p ^ (n + C') < J →
    -((J : ℚ) * (p : ℚ) ^ s) ∈ S → (∀ j : ℤ, j ≠ 0 → -((J : ℚ) * (p : ℚ) ^ (s + f * j)) ∉ S) →
    u ∈ RadiusValuationAtLeast p ι 0 0 → β' ∈ GG p ι 1 0 C' ∩ RadiusValuationAtLeast p ι 0 (-1) →
    CongruentModFrobeniusCoboundary p f ((n : ℤ) + 1) β' (u + ∑ e ∈ S, c e * tm p (τ e)) → c (-((J : ℚ) * (p : ℚ) ^ s)) ∈ WittDigitsVanishBelow p ((n : ℤ) + 1))

def FrobeniusCoinvariantsStep : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (f n cn C' : ℕ) (k : ℤ) (z : P) (e x₀ : ℚ) (g : P →+* P') (W : WittFractionField p P →+* WittFractionField p P')
    (β : WittFractionField p P) (β' : WittFractionField p P'), 3 < p → ι z = HahnSeries.single 1 1 → ScalesValuation ι ι' e g → ActsOnDigits p g W →
    SwB p ι f z β n cn → β' ∈ GG p ι' 1 0 C' ∩ RadiusValuationAtLeast p ι' 0 (-1) → Ce p f β' (W β) → HasDenominatorDvdPow p (k - 1) e →
    3 * (p : ℚ) ^ (n + C') < e * cn * (p : ℚ) ^ k → x₀ ∈ (ι' (g z)).support → ¬ HasDenominatorDvdPow p (k - 1) x₀ →
    x₀ ≤ e * (1 + 2 * (cn : ℚ) / 3) → (∀ x ∈ (ι' (g z)).support, x ≤ e * (1 + 2 * (cn : ℚ) / 3) → HasDenominatorDvdPow p k x) →
    ∃ x ∈ (ι' (g z)).support, x ≤ e * (1 + cn) ∧ ¬ HasDenominatorDvdPow p (k + f - 1) x)

def FrobeniusCoinvariantsProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (f A C C' : ℕ) (z : P) (e : ℚ) (g : P →+* P') (W : WittFractionField p P →+* WittFractionField p P') (β : WittFractionField p P)
    (β' : WittFractionField p P'), 3 < p → ι z = HahnSeries.single 1 1 → A < f → ScalesValuation ι ι' e g → ActsOnDigits p g W → HasDominantPosition p ι f z β C →
    HasSupportLevelBound p ι' e (g z) A C → β' ∈ GG p ι' 1 0 C' ∩ RadiusValuationAtLeast p ι' 0 (-1) → Ce p f β' (W β) → ∃ k, g z ∈ LaurentFieldOfLevel p ι' k)

def Res : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (f : ℕ) (z : P) (e : ℚ) (g : P →+* P') (k : ℤ) (η : ℚ) (c : P'), 1 ≤ f →
    ι z = HahnSeries.single 1 1 → ScalesValuation ι ι' e g → g z ∈ LaurentFieldOfLevel p ι' k → 0 < η →
    (∀ x, ((-η : ℚ) : WithTop ℚ) ≤ vv ι x → ∃ w, c * g (x ^ p ^ f - x) = w ^ p ^ f - w) →
    ∃ c₀, c₀ ^ p ^ f = c₀ ∧ 0 < vv ι' (c - c₀))

end Loc
end G
end PadicSections
