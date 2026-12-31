import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.BilateralSums
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (R : ValuedFrobeniusRingDatum p P)

def TendsToModDeep (x : ℕ → WittFractionField p P) (s : R.B) : Prop := ∀ (N : ℤ) (D : ℚ), ∀ᶠ I in Filter.atTop,
  ∃ y ∈ B0 p ι ρ₀, x I - y ∈ DeepDigitsBelow p ι N D ∧ s - R.j y ∈ DeepCompletionElements p ι ρ₀ R N D

def ConvergenceFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (x x' : ℕ → WittFractionField p P) (s s' : R.B), TendsToModDeep p ι ρ₀ R x s → TendsToModDeep p ι ρ₀ R x' s' →
    TendsToModDeep p ι ρ₀ R (x - x') (s - s') ∧ (IsNullSequence₂ p ι x ↔ s = 0) ∧
    (∀ c, (⇑(fb p))^[f] c = c → TendsToModDeep p ι ρ₀ R (fun I => c * x I) (R.j c * s)) ∧
    ∀ y ∈ B0 p ι ρ₀, ∀ (N : ℤ) (D : ℚ), EventuallyNear p ι x y N D ↔ s - R.j y ∈ DeepCompletionElements p ι ρ₀ R N D)

def ConvergenceSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (d : ℕ) (b : WittFractionField p P) (ρ h : ℚ), ρ₀ < ρ → IsUnitWithoutZerosBeyondRadius p ι ρ₀ b →
    (∀ s ∈ TwistedFrobeniusEigenvectors p f R d b, ((h * ρ : ℚ) : WithTop ℚ) ≤ R.v ρ s →
      ∃ x : ℕ → WittFractionField p P, (∀ I, x I ∈ B0 p ι ρ₀) ∧ IsEigenSequence p ι f d b ρ h x ∧ TendsToModDeep p ι ρ₀ R x s) ∧
    ∀ x : ℕ → WittFractionField p P, IsEigenSequence p ι f d b ρ h x →
      ∃ s ∈ TwistedFrobeniusEigenvectors p f R d b, ((h * ρ : ℚ) : WithTop ℚ) ≤ R.v ρ s ∧ TendsToModDeep p ι ρ₀ R x s)

def J6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (N : ℤ) (D ρ₁ ρ ρ₂ c₁ c₂ : ℚ) (s : R.B), ρ₀ < ρ₁ → ρ₁ < ρ → ρ < ρ₂ →
    s ∈ DeepCompletionElements p ι ρ₀ R N D → (c₁ : WithTop ℚ) ≤ R.v ρ₁ s → (c₂ : WithTop ℚ) ≤ R.v ρ₂ s →
    ((min (c₁ + N * (ρ - ρ₁)) (D * (1 - ρ / ρ₂) + c₂ * ρ / ρ₂) : ℚ) : WithTop ℚ) ≤ R.v ρ s)

def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (s : R.B) (n : ℤ) (e ρ₁ : ℚ), (∀ ρ > ρ₁, ((n * ρ + e : ℚ) : WithTop ℚ) ≤ R.v ρ s) →
    ∃ x ∈ B0 p ι ρ₀ ∩ WittDigitsVanishBelow p n, s = R.j x)

def D5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ C : ℚ) (f : ℕ) (b : WittFractionField p P), 1 ≤ f → 0 < C → 100 * C ≤ ρ₀ → IsUnitWithoutZerosBeyondRadius p ι ρ₀ b →
    ∃ u, IsUnitWithoutZerosBeyondRadius p ι ρ₀ u ∧ Bd p ι ρ₀ C (b * (⇑(fb p))^[f] u / u))

def ConvergenceFirstReduction : Prop := J5 → J6 → ConvergenceFirstProperty

def ConvergenceSecondReduction : Prop := J5 → J6 → ConvergenceSecondProperty

end Loc
end G
end PadicSections
