import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.BilateralSums
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

structure UntiltData (p : ℕ) [Fact p.Prime] {P : Type} [Field P] (R : ValuedFrobeniusRingDatum p P) where
  F : Type
  [fl : Field F]
  w : AddValuation F (WithTop ℚ)
  θ : R.B →+* F
  ρ : ℚ

attribute [instance] UntiltData.fl

variable {p} in
def UntiltData.sh {R : ValuedFrobeniusRingDatum p P} (U : UntiltData p R) (x : P) : U.F := U.θ (R.j (tm p x))

def UntiltData.IsUntilt (ρ₀ : ℚ) {R : ValuedFrobeniusRingDatum p P} (U : UntiltData p R) : Prop :=
  ρ₀ < U.ρ ∧ U.w (p : U.F) = (U.ρ : WithTop ℚ) ∧ (∀ x, U.w (U.sh x) = vv ι x) ∧
  (∀ s, R.v U.ρ s ≤ U.w (U.θ s)) ∧ (∀ y, ∃ x, U.w y + (U.ρ : WithTop ℚ) ≤ U.w (y - U.sh x)) ∧
  ∀ y : ℕ → U.F, (∀ n : ℚ, ∀ᶠ i in Filter.atTop, (n : WithTop ℚ) ≤ U.w (y (i + 1) - y i)) →
    ∃ z, ∀ n : ℚ, ∀ᶠ i in Filter.atTop, (n : WithTop ℚ) ≤ U.w (y i - z)

def IsPrimitiveDegreeOne (ρ : ℚ) (u : WittFractionField p P) : Prop :=
  u ∈ WittDigitsVanishBelow p 0 ∩ RadiusValuationAtLeast p ι 0 0 ∧ vv ι (dg p u 0) = (ρ : WithTop ℚ) ∧ vv ι (dg p u 1) = (0 : WithTop ℚ)

def IsEigenvectorInThetaKernel (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P) (U : UntiltData p R) (b : WittFractionField p P) (a : R.B) : Prop :=
  U.IsUntilt p ι ρ₀ ∧ IsUnitWithoutZerosBeyondRadius p ι ρ₀ b ∧ a ∈ TwistedFrobeniusEigenvectors p f R 1 b ∧ a ≠ 0 ∧ U.θ a = 0

def IsBoundaryLift (f : ℕ) (R : ValuedFrobeniusRingDatum p P) (b : WittFractionField p P) (a : R.B) (k : WittFractionField p P) (s : R.B) : Prop :=
  s - (⇑R.ψ)^[f] (R.j ((p : WittFractionField p P) / b) * s) = R.j k * a

def IsBoundaryClass (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P) (U : UntiltData p R) (b : WittFractionField p P) (a : R.B) (y : U.F) (k : WittFractionField p P) :
    Prop :=
  k ∈ B0 p ι ρ₀ ∧ ∃ s, U.θ s = y ∧ IsBoundaryLift p f R b a k s

def T0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ ρ > ρ₀, ∀ u : WittFractionField p P, IsPrimitiveDegreeOne p ι ρ u → ∀ s : R.B, ∃ (x : P) (z : WittFractionField p P),
    z ∈ WittDigitsVanishBelow p 1 ∩ RadiusValuationAtLeast p ι 0 0 ∧ R.j u ∣ s - R.j (tm p x * (1 + z)) ∧ R.v ρ s ≤ vv ι x))

def TEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  ((∀ ρ > ρ₀, ∀ u : WittFractionField p P, IsPrimitiveDegreeOne p ι ρ u →
      ∃ U : UntiltData p R, U.IsUntilt p ι ρ₀ ∧ U.ρ = ρ ∧ U.θ (R.j u) = 0) ∧
    ∀ U : UntiltData p R, U.IsUntilt p ι ρ₀ → ∃ u : WittFractionField p P, IsPrimitiveDegreeOne p ι U.ρ u ∧ ∀ s, U.θ s = 0 ↔ R.j u ∣ s))

def T1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ b : WittFractionField p P, ∀ a ∈ TwistedFrobeniusEigenvectors p f R 1 b, IsUnitWithoutZerosBeyondRadius p ι ρ₀ b → a ≠ 0 → ∀ ρ₁ > ρ₀,
    ∃ (ρ : ℚ) (u : WittFractionField p P), ρ₁ ≤ ρ ∧ ρ < (p : ℚ) ^ f * ρ₁ ∧ IsPrimitiveDegreeOne p ι ρ u ∧ R.j u ∣ a))

def T2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (U : UntiltData p R) (b : WittFractionField p P) (a : R.B), IsEigenvectorInThetaKernel p ι ρ₀ f R U b a →
    ∀ (d : ℕ) (b' : WittFractionField p P) (s t : R.B), IsUnitWithoutZerosBeyondRadius p ι ρ₀ b' → U.θ s = 0 →
      s - (⇑R.ψ)^[f] (R.j ((p : WittFractionField p P) ^ d / b') * s) = t * a → a ∣ s))

def T3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (U : UntiltData p R) (d : ℕ) (C : ℚ) (b : WittFractionField p P), U.IsUntilt p ι ρ₀ → 2 ≤ d → Bd p ι ρ₀ C b →
    ∀ y : U.F, ∃ s ∈ TwistedFrobeniusEigenvectors p f R d b, U.θ s = y ∧ R.v U.ρ s = U.w y))

def T6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (U : UntiltData p R) (b : WittFractionField p P) (a : R.B), IsEigenvectorInThetaKernel p ι ρ₀ f R U b a →
    (∀ k : WittFractionField p P, IsBoundaryClass p ι ρ₀ f R U b a 0 k ↔ ∃ r ∈ B0 p ι ρ₀, k = r - (⇑(fb p).symm)^[f] r) ∧
    ∃ c : ℚ, ∀ (n : ℤ) (y : U.F), (((n : ℚ) * U.ρ + c : ℚ) : WithTop ℚ) ≤ U.w y →
      ∃ k ∈ WittDigitsVanishBelow p n, IsBoundaryClass p ι ρ₀ f R U b a y k))

def T7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (U : UntiltData p R) (C : ℚ) (b : WittFractionField p P) (a : R.B), IsEigenvectorInThetaKernel p ι ρ₀ f R U b a → Bd p ι ρ₀ C b →
    ∃ y₀ : U.F, U.w y₀ = R.v U.ρ a ∧ ∃ c : ℚ → ℚ, ∀ (η : ℚ) (x : P), 0 < η → 3 * η ≤ U.ρ →
      ((η - U.ρ : ℚ) : WithTop ℚ) ≤ vv ι x → vv ι x ≤ (η : WithTop ℚ) →
      ∃ s : R.B, IsBoundaryLift p f R b a (tm p x) s ∧ (∀ ρ > ρ₀, (c ρ : WithTop ℚ) ≤ R.v ρ s) ∧
        U.w (y₀ * U.sh x) + (η : WithTop ℚ) ≤ U.w (U.θ s - y₀ * U.sh x)))

def T8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (U : UntiltData p R) (C : ℚ) (b : WittFractionField p P) (a : R.B), IsEigenvectorInThetaKernel p ι ρ₀ f R U b a → Bd p ι ρ₀ C b →
    ∃ y₀ : U.F, U.w y₀ = R.v U.ρ a ∧
      (∀ y : U.F, U.w y₀ < U.w y → ∃ k ∈ WittDigitsVanishBelow p 1, IsBoundaryClass p ι ρ₀ f R U b a y k) ∧
      ∀ η : ℚ, 0 < η → ∃ τ : P, ((U.ρ / 2 : ℚ) : WithTop ℚ) ≤ vv ι (τ - 1) ∧
        ∀ x : P, ((η - U.ρ : ℚ) : WithTop ℚ) ≤ vv ι x →
          ∃ k ∈ WittDigitsVanishBelow p 1, IsBoundaryClass p ι ρ₀ f R U b a (y₀ * U.sh x) (tm p (τ * x) + k)))

def T4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  ∀ (ρ₀' : ℚ) (R' : ValuedFrobeniusRingDatum p P'), R'.IsNormCompletion p ι' ρ₀' →
  (∀ (U : UntiltData p R) (U' : UntiltData p R') (io : U.F →+* U'.F), U.IsUntilt p ι ρ₀ → U'.IsUntilt p ι' ρ₀' →
    (∀ y : U.F, (0 : WithTop ℚ) < U.w y → (0 : WithTop ℚ) < U'.w (io y)) →
    ∃ g : P →+* P', ScalesValuation ι ι' (U'.ρ / U.ρ) g ∧ ∀ x : P, io (U.sh x) = U'.sh (g x)))

def BMap : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  ∀ (ρ₀' : ℚ) (R' : ValuedFrobeniusRingDatum p P'), R'.IsNormCompletion p ι' ρ₀' →
  (∀ (e : ℚ) (g : P →+* P'), ScalesValuation ι ι' e g →
    ∃ W : WittFractionField p P →+* WittFractionField p P', (∀ (x : WittFractionField p P) (r : ℤ), dg p (W x) r = g (dg p x r)) ∧
      (e * ρ₀ ≤ ρ₀' → ∃ G : R.B →+* R'.B, (∀ x ∈ B0 p ι ρ₀, G (R.j x) = R'.j (W x)) ∧
        (∀ s, G (R.ψ s) = R'.ψ (G s)) ∧ ∀ (ρ : ℚ) (s : R.B) (c : ℚ), ρ₀' < e * ρ →
          ((c : WithTop ℚ) ≤ R.v ρ s ↔ ((e * c : ℚ) : WithTop ℚ) ≤ R'.v (e * ρ) (G s)))))

end Loc
end G
end PadicSections
