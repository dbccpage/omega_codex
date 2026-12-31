import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds

noncomputable section

namespace PadicSections
namespace G
namespace Loc

def ApproximateEigenvectorNearTrue : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f m θ : ℕ) (c : ℤ) (b : WittFractionField p P) (ρ D : ℚ) (N l : ℕ) (x : WittFractionField p P),
    IsBoundedMultiplier p ι f m θ c b → 1 < ρ → x ∈ WittDigitsVanishBelow p (-(l : ℤ)) → TwistedFrobeniusOperator p f m b x - x ∈ DeepDigitsBelow p ι (N : ℤ) D →
    (m : ℚ) * ρ ≤ D → (N : ℚ) + (l : ℚ) + 2 * (m : ℚ) + 1 ≤ D →
    ∃ s : ℕ → WittFractionField p P, IsEigenSequence p ι f m b ρ (-(l : ℚ)) s ∧ EventuallyNear p ι s x (N : ℤ) D)

def ApproximateEigenvectorUnboundedPoles : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f m θ : ℕ) (c : ℤ) (b : WittFractionField p P) (ρ : ℚ) (a : ℕ → WittFractionField p P) (C : ℕ),
    IsBoundedMultiplier p ι f m θ c b → 1 < ρ → FiniteLevelEigenSequenceProperty p ι f m θ b ρ a → IsEigenSequence p ι f m b ρ 0 a → ¬ IsNullSequence₂ p ι a →
    (∀ N, HasFiniteLevelUpTo p ι θ C a N) → ∃ C' : ℕ, ∀ (N : ℕ) (x : WittFractionField p P),
      x ∈ GG p ι θ (-((C * Nat.log 2 (N + 2) : ℕ) : ℤ)) (C : ℤ) →
      TwistedFrobeniusOperator p f m b x - x ∈ DeepDigitsBelow p ι (N : ℤ) ((C' : ℚ) * ((N : ℚ) + 1)) →
      ∃ (c₀ : WittFractionField p P) (s' : ℕ → WittFractionField p P), (⇑(fb p))^[f] c₀ = c₀ ∧
        c₀ ∈ WittDigitsVanishBelow p (-((C' * Nat.log 2 (N + 2) : ℕ) : ℤ)) ∧
        IsEigenSequence p ι f m b ρ ((1 - (m : ℚ) * (θ : ℚ) / (f : ℚ)) * (N : ℚ) -
          (C' : ℚ) * (Nat.log 2 (N + 2) : ℚ)) s' ∧
        EventuallyNear p ι (fun I => c₀ * a I + s' I) x ((N : ℤ) - (m : ℤ)) (ρ * ((N : ℚ) + 1)))

def DD : Prop := D1 ∧ D2 ∧ D3
def EigenvectorFirstReduction : Prop := DD → Z1
def EigenvectorSecondReduction : Prop := DD → Z2 → U1
def EigenvectorThirdReduction : Prop := DD → Z2 → ApproximateEigenvectorNearTrue
def ApproximateEigenvectorReduction : Prop := DD → Z2 → FLf → U1 → ApproximateEigenvectorNearTrue → ApproximateEigenvectorUnboundedPoles ∧ ApproximateEigenvectorProperty

end Loc
end G
end PadicSections
