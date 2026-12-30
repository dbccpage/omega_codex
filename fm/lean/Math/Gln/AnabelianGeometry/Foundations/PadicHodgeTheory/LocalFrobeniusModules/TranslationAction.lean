import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (f : ℕ)

def IsTranslationAction (z a : P) (β₀ β : WittFractionField p P) : Prop := ∃ (G : P →+* P) (W : WittFractionField p P →+* WittFractionField p P),
  (∀ x, vv ι (G x) = vv ι x) ∧ G z = z + a ∧ (∀ c, (ι c).support ⊆ {0} → G c = c) ∧ ActsOnDigits p G W ∧
  Ce p f β (W β₀)

def DeterminedByActionOnClasses : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (f : ℕ) (z : P) (e e' : ℚ) (g g' : P →+* P') (k : ℤ), 1 ≤ f →
    ι z = HahnSeries.single 1 1 → ScalesValuation ι ι' e g → ScalesValuation ι ι' e' g' → g z ∈ LaurentFieldOfLevel p ι' k → g' z ∈ LaurentFieldOfLevel p ι' k →
    (∀ x, ∃ w, (0 : WithTop ℚ) ≤ vv ι' (g x - g' x - (w ^ p ^ f - w))) →
    ∃ i j : ℕ, ∀ x, g' x ^ p ^ (f * i) = g x ^ p ^ (f * j))

def TranslationShiftProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) (η : ℚ) (n : ℤ), 1 ≤ f → 0 < η → ∀ x ∈ WittDigitsVanishBelow p n, ∃ r ∈ WittDigitsVanishBelow p n,
    x - (r - (⇑(fb p).symm)^[f] r) ∈ RadiusValuationAtLeast p ι 0 (-η) ∧
    ∀ ρ c : ℚ, 0 ≤ ρ → c ≤ n * ρ → x ∈ RadiusValuationAtLeast p ι ρ c → r ∈ RadiusValuationAtLeast p ι ρ c)

end Loc
end G
end PadicSections
