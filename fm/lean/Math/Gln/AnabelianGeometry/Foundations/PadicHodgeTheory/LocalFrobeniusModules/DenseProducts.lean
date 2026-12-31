import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SingleWord
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TensorSquares

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P)

def DenseProductsStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (O W R₁ : Type) [CommRing O] [CommRing R₁] [Algebra O R₁] (D : D6 O R₁ W)
    (o : O →+* WittFractionField p P) (θ C C₁ : ℕ) (U : UntiltData p R) (β₀ b : WittFractionField p P) (a : R.B) (β : W → WittFractionField p P)
    [Algebra O U.F], IsFrobeniusFixedRing p f o → o D.p = (p : WittFractionField p P) → (∀ c, algebraMap O U.F c = U.θ (R.j (o c))) →
    WordSystemCondition p ι ρ₀ f R θ C U β₀ b a β → (∀ γ, CongruentModFrobeniusCoboundary p f ((D.dp γ : ℤ) - C₁) (β γ) β₀) →
    (∀ (N : ℚ) k, D.Z N k → CongruentModFrobeniusCoboundary p f (⌊N⌋ - C₁) (WittLinearCombination p o (fun γ => β₀ - β γ) k) 0) →
    ∃ (d : W → U.F) (C₂ : ℕ), D.ValuationValueCondition U.w U.ρ d C₂ ∧
      (∀ (n : ℕ) γ (κ : WittFractionField p P), n ≤ D.dp γ + D.C → IsBoundaryClass p ι ρ₀ f R U b a (d γ) κ →
        CongruentModFrobeniusCoboundary p f (⌊(9 / 5 * n : ℚ)⌋ - C₂) κ (β₀ - β γ)) ∧
      ∀ k : W →₀ O, ∃ s : R.B, U.θ s = (k.sum fun γ c => c • d γ) ∧ HasHeightAtRadius p R U.ρ (-(C₂ : ℚ)) s ∧
        ∀ M : ℕ, IsApproximableAtLevel p ι ρ₀ R ((2 * θ * M + C₂ : ℕ) : ℤ) U.ρ (M : ℚ) s))

def IsBoundedUnit (C : ℚ) (b : WittFractionField p P) : Prop := IsUnitWithoutZerosBeyondRadius p ι ρ₀ b ∧ ((-C : ℚ) : WithTop ℚ) ≤ vv ι (dg p b 0) ∧
  vv ι (dg p b 0) ≤ (C : WithTop ℚ) ∧ 100 * (C + 1) ≤ ρ₀

def Cv : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (ρ₁ ρ ρ₂ h : ℚ) (s : R.B), ρ₀ < ρ₁ → ρ₁ ≤ ρ → ρ ≤ ρ₂ → HasHeightAtRadius p R ρ₁ h s →
    HasHeightAtRadius p R ρ₂ h s → HasHeightAtRadius p R ρ h s))

def T9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (d : ℕ) (C : ℚ) (b : WittFractionField p P), 1 ≤ d → IsBoundedUnit p ι ρ₀ C b → ∀ ρ > ρ₀, ∀ t : R.B,
    ∃ s, s - TwistedFrobeniusIterate p f R d b s = t ∧ R.v ρ t ≤ R.v ρ s))

def T8u : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (U : UntiltData p R) (C : ℚ) (b : WittFractionField p P) (a : R.B), IsEigenvectorInThetaKernel p ι ρ₀ f R U b a → IsBoundedUnit p ι ρ₀ C b →
    ∃ y₀ : U.F, U.w y₀ = R.v U.ρ a ∧
      (∀ y : U.F, U.w y₀ < U.w y → ∃ k ∈ WittDigitsVanishBelow p 1, IsBoundaryClass p ι ρ₀ f R U b a y k) ∧
      ∀ η : ℚ, 0 < η → ∃ τ : P, ((U.ρ / 2 : ℚ) : WithTop ℚ) ≤ vv ι (τ - 1) ∧
        ∀ x : P, ((η - U.ρ : ℚ) : WithTop ℚ) ≤ vv ι x →
          ∃ k ∈ WittDigitsVanishBelow p 1, IsBoundaryClass p ι ρ₀ f R U b a (y₀ * U.sh x) (tm p (τ * x) + k)))

def ThetaPreservesLevels : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (U : UntiltData p R) (b : WittFractionField p P) (a : R.B) (e : ℤ) (M : ℕ) (s : R.B), IsEigenvectorInThetaKernel p ι ρ₀ f R U b a →
    2 ≤ f → 4 * ρ₀ ≤ U.ρ → ¬ HasHeightAtRadius p R U.ρ 1 a → IsApproximableAtLevel p ι ρ₀ R e U.ρ ((M : ℚ) + 4) a →
    IsApproximableAtLevel p ι ρ₀ R e U.ρ ((M : ℚ) + 2) s → HasHeightAtRadius p R U.ρ 0 s → ¬ ValuationGeHeightMulRadius U.w U.ρ (M : ℚ) (U.θ s) →
    ∃ x ∈ LaurentFieldOfLevel p ι (e + 2 * M + 4), U.w (U.θ s) + ((U.ρ / 2 : ℚ) : WithTop ℚ) ≤ U.w (U.θ s - U.sh x)))

def ProductsDense : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (d d' : ℕ) (C : ℚ) (b b' : WittFractionField p P), 1 ≤ d → 1 ≤ d' → 100 * (2 * C + 2) ≤ ρ₀ →
    IsBoundedUnit p ι ρ₀ C b → IsBoundedUnit p ι ρ₀ C b' → ∀ ρ : ℚ, 2 * ρ₀ ≤ ρ → ∀ s ∈ TwistedFrobeniusEigenvectors p f R (d + d') (b * b'), ∀ N : ℚ,
    ∃ t : List (R.B × R.B), (∀ x ∈ t, x.1 ∈ TwistedFrobeniusEigenvectors p f R d b ∧ x.2 ∈ TwistedFrobeniusEigenvectors p f R d' b') ∧ HasHeightAtRadius p R ρ N (s - mu t)))

def DenseProductsReduction : Prop := ExponentialProperty → J7 → H1 → Cv → T6 → T9 → DenseProductsStatement

end Loc
end G
end PadicSections
