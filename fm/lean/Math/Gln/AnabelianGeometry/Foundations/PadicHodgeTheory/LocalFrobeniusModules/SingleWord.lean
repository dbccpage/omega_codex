import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Multipliers
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Convergence
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.HeightsAndLattices
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ConstantDescent
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ExponentialLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ApproximateEigenvector
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P)

def J7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f θ : ℕ) (k n N : ℤ) (ρ h : ℚ) (x : WittFractionField p P), 1 ≤ f → 1 ≤ θ → 0 ≤ h → h ≤ ρ → 0 ≤ k →
    1 ≤ n → x ∈ GG p ι θ 0 k ∩ RadiusValuationAtLeast p ι ρ h ∩ WittDigitsVanishBelow p n → CongruentModFrobeniusCoboundary p f N x 0 →
    ∃ y ∈ GG p ι θ 0 k ∩ RadiusValuationAtLeast p ι ρ h ∩ WittDigitsVanishBelow p n, (⇑(fb p))^[f] y ∈ RadiusValuationAtLeast p ι ρ h ∧
      x - ((⇑(fb p))^[f] y - y) ∈ WittDigitsVanishBelow p N)

def HasHeightAtRadius (ρ h : ℚ) (s : R.B) : Prop := ValuationGeHeightMulRadius (R.v ρ) ρ h s

def TwistedFrobeniusIterate (d : ℕ) (b : WittFractionField p P) (s : R.B) : R.B := (⇑R.ψ)^[f] (R.j ((p : WittFractionField p P) ^ d / b) * s)

def IsLevelApproximable (θ C N : ℕ) (ρ : ℚ) (s : R.B) : Prop :=
  ∃ σ ∈ GG p ι θ (-((C * Nat.log 2 (N + 2) : ℕ) : ℤ)) (C : ℤ) ∩ B0 p ι ρ₀, HasHeightAtRadius p R ρ (N : ℚ) (s - R.j σ)

def HasFiniteLevelOnRange (θ C : ℕ) (ρ : ℚ) (s : R.B) : Prop := ∀ (N : ℕ) (ρ' : ℚ), ρ ≤ ρ' →
  ρ' ≤ ρ * ((N : ℚ) + 2) ^ 3 → IsLevelApproximable p ι ρ₀ R θ C N ρ' s

def ApproximateEigenCondition (θ m : ℕ) (ρ : ℚ) (b : WittFractionField p P) (a : R.B) : Prop := ∀ C : ℕ, ∃ C' : ℕ,
  ∀ (N : ℕ) (ρ' : ℚ) (s s' : R.B), ρ * ((N : ℚ) + 2) ^ 2 ≤ ρ' → ρ' ≤ ρ * ((N : ℚ) + 2) ^ 3 →
    s = TwistedFrobeniusIterate p f R m b s' → HasHeightAtRadius p R ρ' (N : ℚ) (s' - s) → IsLevelApproximable p ι ρ₀ R θ C N ρ' s →
    HasHeightAtRadius p R (2 * ρ₀) (-(C : ℚ)) s → ∃ c, (⇑(fb p))^[f] c = c ∧
      HasHeightAtRadius p R ρ ((1 - (m : ℚ) / 12) * (N : ℚ) - lg C' N) (s - R.j c * a)

def SingleWordStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (m θ : ℕ) (c : ℤ) (b : WittFractionField p P) (ρ : ℚ) (x : ℕ → WittFractionField p P) (a : R.B) (C : ℕ),
    IsBoundedMultiplier p ι f m θ c b → 12 * θ ≤ f → 1 ≤ ρ₀ → 100 * ρ₀ ≤ ρ → FiniteLevelEigenSequenceProperty p ι f m θ b ρ x → IsEigenSequence p ι f m b ρ 0 x →
    TendsToModDeep p ι ρ₀ R x a → a ≠ 0 → (∀ N, HasFiniteLevelUpTo p ι θ C x N) → ApproximateEigenCondition p ι ρ₀ f R θ m ρ b a))

def CompletedFiniteLevelProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (θ : ℕ) (c : ℤ) (ρ : ℚ) (C : ℕ), 1 ≤ ρ₀ → 100 * ρ₀ ≤ ρ → ∃ C' : ℕ,
    ∀ (b : WittFractionField p P) (x : ℕ → WittFractionField p P) (a : R.B), IsBoundedMultiplier p ι f 1 θ c b → IsEigenSequence p ι f 1 b ρ 0 x →
      TendsToModDeep p ι ρ₀ R x a → (∀ N, HasFiniteLevelUpTo p ι θ C x N) → HasFiniteLevelOnRange p ι ρ₀ R θ C' ρ a))

def IsFrobeniusFixedRing {O : Type} [CommRing O] (o : O →+* WittFractionField p P) : Prop :=
  ∀ x, x ∈ o.range ↔ x ∈ WittDigitsVanishBelow p 0 ∧ (⇑(fb p))^[f] x = x

def WittLinearCombination {O I : Type} [CommRing O] (o : O →+* WittFractionField p P) (β : I → WittFractionField p P) (k : I →₀ O) : WittFractionField p P :=
  k.sum fun γ c => o c * β γ

def IsApproximableAtLevel (e : ℤ) (ρ M : ℚ) (s : R.B) : Prop :=
  ∃ σ ∈ B0 p ι ρ₀, (∀ r, dg p σ r ∈ LaurentFieldOfLevel p ι e) ∧ HasHeightAtRadius p R ρ M (s - R.j σ)

def SingleWordCondition (θ C : ℕ) (ρ : ℚ) (β b : WittFractionField p P) (a : R.B) : Prop :=
  β ∈ GG p ι θ 0 (C : ℤ) ∩ RadiusValuationAtLeast p ι 0 (-1 / 2) ∧ IsWittExponentialOf p b β ∧ a ∈ TwistedFrobeniusEigenvectors p f R 1 b ∧ HasHeightAtRadius p R ρ 0 a ∧
    ¬ HasHeightAtRadius p R ρ 1 a ∧ HasFiniteLevelOnRange p ι ρ₀ R θ C ρ a

def WordSystemCondition {W : Type} (θ C : ℕ) (U : UntiltData p R) (β₀ b : WittFractionField p P) (a : R.B) (β : W → WittFractionField p P) : Prop :=
  p ≠ 2 ∧ 1 ≤ θ ∧ 12 * θ ≤ f ∧ 200 ≤ ρ₀ ∧ 100 * ρ₀ ≤ U.ρ ∧ IsEigenvectorInThetaKernel p ι ρ₀ f R U b a ∧
    SingleWordCondition p ι ρ₀ f R θ C U.ρ β₀ b a ∧ ApproximateEigenCondition p ι ρ₀ f R θ 1 U.ρ b a ∧
    ApproximateEigenCondition p ι ρ₀ f R θ 2 U.ρ (b ^ 2) (a ^ 2) ∧ ∀ γ, ∃ b' a', SingleWordCondition p ι ρ₀ f R θ C U.ρ (β γ) b' a'

def SingleWordEigenvectorReduction : Prop := DD → FLf → ApproximateEigenvectorUnboundedPoles → H1 → J5 → J6 → ConvergenceFirstProperty → ConvergenceSecondProperty → SingleWordStatement

def CompletedFiniteLevelReduction : Prop := DD → Z3 → H1 → J6 → ConvergenceFirstProperty → ConvergenceSecondProperty → CompletedFiniteLevelProperty

end Loc
end G
end PadicSections
