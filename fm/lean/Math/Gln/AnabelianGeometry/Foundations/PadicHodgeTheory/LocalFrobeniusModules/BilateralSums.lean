import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TwistedFrobeniusOperator

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def B0 (ρ₀ : ℚ) : Set (WittFractionField p P) := {x | ∀ ρ > ρ₀, ∃ c, x ∈ RadiusValuationAtLeast p ι ρ c}

structure ValuedFrobeniusRingDatum (p : ℕ) [Fact p.Prime] (P : Type) [Field P] where
  B : Type
  [cr : CommRing B]
  j : WittFractionField p P → B
  ψ : B →+* B
  v : ℚ → AddValuation B (WithTop ℚ)

attribute [instance] ValuedFrobeniusRingDatum.cr

def ConvergesAtAllLargerRadii (ρ₀ : ℚ) (R : ValuedFrobeniusRingDatum p P) (s : ℕ → R.B) (t : R.B) : Prop :=
  ∀ ρ > ρ₀, ∀ n : ℚ, ∀ᶠ i in Filter.atTop, (n : WithTop ℚ) ≤ R.v ρ (s i - t)

def ValuedFrobeniusRingDatum.IsNormCompletion (ρ₀ : ℚ) (R : ValuedFrobeniusRingDatum p P) : Prop := 0 < ρ₀ ∧ R.j 1 = 1 ∧
  (∀ x ∈ B0 p ι ρ₀, R.ψ (R.j x) = R.j ((fb p).symm x) ∧
    ∀ y ∈ B0 p ι ρ₀, R.j (x + y) = R.j x + R.j y ∧ R.j (x * y) = R.j x * R.j y) ∧
  (∀ ρ > ρ₀, (∀ x ∈ B0 p ι ρ₀, ∀ c : ℚ, (c : WithTop ℚ) ≤ R.v ρ (R.j x) ↔ x ∈ RadiusValuationAtLeast p ι ρ c) ∧
    ∀ s, (R.v ρ s = ⊤ → s = 0) ∧ p • R.v ρ (R.ψ s) = R.v ((p : ℚ) * ρ) s) ∧
  (∀ s, ∃ x : ℕ → WittFractionField p P, (∀ i, x i ∈ B0 p ι ρ₀) ∧ ConvergesAtAllLargerRadii p ρ₀ R (fun i => R.j (x i)) s) ∧
  ∀ s : ℕ → R.B, ConvergesAtAllLargerRadii p ρ₀ R (fun i => s (i + 1) - s i) 0 → ∃ t, ConvergesAtAllLargerRadii p ρ₀ R s t

def TwistedFrobeniusEigenvectors (f : ℕ) (R : ValuedFrobeniusRingDatum p P) (d : ℕ) (b : WittFractionField p P) : Set R.B :=
  {s | s = (⇑R.ψ)^[f] (R.j ((p : WittFractionField p P) ^ d / b) * s)}

def DeepCompletionElements (ρ₀ : ℚ) (R : ValuedFrobeniusRingDatum p P) (N : ℤ) (D : ℚ) : Set R.B :=
  {s | ∃ y ∈ B0 p ι ρ₀ ∩ DeepDigitsBelow p ι N D, ∃ ρ > ρ₀, ((N * ρ + D : ℚ) : WithTop ℚ) ≤ R.v ρ (s - R.j y)}

def Orb (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P) (d : ℕ) (b G σ : WittFractionField p P) (s : R.B) : Prop :=
  TwistedFrobeniusOperator p f d b σ = σ + G ∧ σ ∈ B0 p ι ρ₀ ∧ ConvergesAtAllLargerRadii p ρ₀ R (fun I => R.j ((TwistedFrobeniusOperator p f d b)^[I] σ)) s

def Bd (ρ₀ C : ℚ) (b : WittFractionField p P) : Prop :=
  IsUnitWithoutZerosBeyondRadius p ι ρ₀ b ∧ b ∈ RadiusValuationAtLeast p ι 0 (-C) ∧ vv ι (dg p b 0) ≤ C ∧ 100 * C ≤ ρ₀

def VMul : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ ρ₀ ρ : ℚ, 0 < ρ₀ → ρ₀ < ρ → ∀ x ∈ B0 p ι ρ₀, ∀ y ∈ B0 p ι ρ₀, ∀ c c' : ℚ,
    x * y ∈ RadiusValuationAtLeast p ι ρ (c + c') → x ∈ RadiusValuationAtLeast p ι ρ c ∨ y ∈ RadiusValuationAtLeast p ι ρ c')

def BEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ ρ₀ : ℚ, 0 < ρ₀ → ∃ R : ValuedFrobeniusRingDatum p P, R.IsNormCompletion p ι ρ₀)

def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (d : ℕ) (b : WittFractionField p P), IsUnitWithoutZerosBeyondRadius p ι ρ₀ b →
    (∀ s ∈ TwistedFrobeniusEigenvectors p f R d b, (∀ t ∈ TwistedFrobeniusEigenvectors p f R d b, s - t ∈ TwistedFrobeniusEigenvectors p f R d b) ∧
      (∀ (d' : ℕ) (b' : WittFractionField p P), IsUnitWithoutZerosBeyondRadius p ι ρ₀ b' → ∀ t ∈ TwistedFrobeniusEigenvectors p f R d' b', s * t ∈ TwistedFrobeniusEigenvectors p f R (d + d') (b * b')) ∧
      ∀ ρ > ρ₀, R.v ((p : ℚ) ^ f * ρ) s + ((d * (p : ℚ) ^ f * ρ : ℚ) : WithTop ℚ) =
        p ^ f • R.v ρ s + vv ι (dg p b 0)) ∧
    (∀ s, s ∈ TwistedFrobeniusEigenvectors p f R 0 b ↔ ∃ u ∈ B0 p ι ρ₀, b * (⇑(fb p))^[f] u = u ∧ s = R.j u) ∧
    ∀ ρ > ρ₀, ∀ s : ℕ → R.B, (∀ i, s i ∈ TwistedFrobeniusEigenvectors p f R d b) →
      (∀ n : ℚ, ∀ᶠ i in Filter.atTop, (n : WithTop ℚ) ≤ R.v ρ (s (i + 1) - s i)) →
      ∃ t ∈ TwistedFrobeniusEigenvectors p f R d b, ConvergesAtAllLargerRadii p ρ₀ R s t))

def J5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (N : ℤ) (D : ℚ), (∀ s ∈ DeepCompletionElements p ι ρ₀ R N D, ∀ t ∈ DeepCompletionElements p ι ρ₀ R N D, s - t ∈ DeepCompletionElements p ι ρ₀ R N D) ∧
    (∀ x ∈ B0 p ι ρ₀, R.j x ∈ DeepCompletionElements p ι ρ₀ R N D ↔ x ∈ DeepDigitsBelow p ι N D) ∧
    ∀ s, ∃ σ ∈ B0 p ι ρ₀, (∀ N' : ℤ, s - R.j σ ∈ DeepCompletionElements p ι ρ₀ R N' D) ∧
      ∀ r, ∀ e ∈ (ι (dg p σ r)).support, e < D))

def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (d : ℕ) (C : ℚ) (b : WittFractionField p P) (δ : ℚ), 1 ≤ d → Bd p ι ρ₀ C b → C < ((p : ℚ) ^ f - 1) * δ →
    (∀ G ∈ RadiusValuationAtLeast p ι 0 δ, ∃ (σ : WittFractionField p P) (s : R.B), Orb p ι ρ₀ f R d b G σ s ∧ s ∈ TwistedFrobeniusEigenvectors p f R d b ∧
      ∀ N : ℤ, s - R.j σ ∈ DeepCompletionElements p ι ρ₀ R N δ) ∧
    ∀ s ∈ TwistedFrobeniusEigenvectors p f R d b, (∀ σ ∈ B0 p ι ρ₀, (∀ N : ℤ, s - R.j σ ∈ DeepCompletionElements p ι ρ₀ R N δ) →
        TwistedFrobeniusOperator p f d b σ - σ ∈ RadiusValuationAtLeast p ι 0 δ ∧ Orb p ι ρ₀ f R d b (TwistedFrobeniusOperator p f d b σ - σ) σ s) ∧
      ∀ (N : ℤ) (i : ℕ), ∀ ρ > ρ₀, 3 * (d : ℚ) * ρ * ((p : ℚ) ^ f) ^ i ≤ δ → s ∈ DeepCompletionElements p ι ρ₀ R N δ →
        ((((N : ℚ) + (d : ℚ) * (i : ℚ)) * ρ : ℚ) : WithTop ℚ) ≤ R.v ρ s))

end Loc
end G
end PadicSections
