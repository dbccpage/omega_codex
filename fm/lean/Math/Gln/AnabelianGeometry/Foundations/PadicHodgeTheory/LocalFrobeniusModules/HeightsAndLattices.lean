import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Loc

structure D6 (O R W : Type) [CommRing O] [CommRing R] [Algebra O R] where
  (p : O) (C : ℕ) (x : R) (H H' : Submodule O R) (B Λ : ℤ → Submodule O R) (U : Finset R)
  (dp : W → ℕ) (g : ℕ → W → R) (Z : ℚ → (W →₀ O) → Prop)

def lg (C n : ℕ) : ℚ := C * (Nat.log 2 n + 1)

def ValuationGeHeightMulRadius {E : Type} [CommRing E] (v : AddValuation E (WithTop ℚ)) (ρ h : ℚ) (y : E) : Prop :=
  ((h * ρ : ℚ) : WithTop ℚ) ≤ v y

variable {O R W : Type} [CommRing O] [CommRing R] [Algebra O R] (D : D6 O R W)

def D6.l (n : ℕ) : ℚ := lg D.C n

def D6.HasSupportDepthGe (n : ℕ) (k : W →₀ O) : Prop := ∀ γ ∈ k.support, n ≤ D.dp γ + D.C

def D6.Gen (n h : ℤ) (y : R) : Prop := ∃ T : ℕ → List (ℤ × ℤ × R × R),
  (∀ r, ∀ t ∈ T r, t.2.2.1 ∈ D.U ∧ t.2.2.2 ∈ D.Λ t.2.1 ∧ 0 ≤ t.1 ∧ 2 * n + r ≤ t.1 + t.2.1 + D.C ∧
    h ≤ t.1 + t.2.1 + D.C ∧ 100 * (n - D.C) ≤ 100 * min t.1 t.2.1 + r) ∧
  ∀ r₀ : ℕ, (r₀ : ℤ) ≤ n → y - ∑ r ∈ Finset.range r₀,
    ((T r).map fun t => D.p ^ t.1.toNat • (t.2.2.1 * t.2.2.2)).sum ∈ D.B (2 * n + r₀ - D.C)

def D6.IsAdmissibleLatticeData : Prop := IsUnit (algebraMap O R D.p) ∧ Antitone D.B ∧ Antitone D.Λ ∧
  (∀ u ∈ D.U, u ∈ D.Λ 0) ∧ D.x ∈ D.B 0 ∧
  (∀ s : R, (D.p • s ∈ D.H → s ∈ D.H) ∧ (s ∈ D.H' → D.x * s ∈ D.H) ∧ (s ∈ D.H → ∃ n, s ∈ D.B n)) ∧
  (∀ n m, D.B n * D.B m ≤ D.B (n + m)) ∧
  (∀ n, D.Λ n ≤ D.H ⊓ D.B (n - D.C) ∧ (∀ s ∈ D.Λ n, D.p • s ∈ D.Λ (n + 1)) ∧
    ∀ s : R, D.p • s ∈ D.B (n + 1) ↔ s ∈ D.B n) ∧
  ∀ n : ℕ,
  (∀ γ, n ≤ D.dp γ + D.C → D.g n γ ∈ D.Λ (n - 2 * D.C) ∧
    ∀ m ≤ n, D.g n γ - D.g m γ ∈ D.B ⌊2 * m - D.l m⌋) ∧
  (∀ s ∈ D.Λ n, ∃ k, D.HasSupportDepthGe n k ∧ s - (k.sum fun γ c => c • D.g n γ) ∈ D.B (4 * n)) ∧
  (∀ k (N : ℤ), D.HasSupportDepthGe n k → (k.sum fun γ c => c • D.g n γ) ∈ D.B N ⊔ D.H'.map (LinearMap.mul O R D.x) →
    D.Z (min N (2 * n) - D.l n) k)

def D6.ValuationValueCondition {E : Type} [Field E] [Algebra O E] (v : AddValuation E (WithTop ℚ)) (ρ : ℚ) (d : W → E)
    (C₂ : ℕ) : Prop :=
  0 < ρ ∧ v (algebraMap O E D.p) = ρ ∧ (∀ c, 0 ≤ v (algebraMap O E c)) ∧ ∀ n : ℕ,
  (∀ γ, n ≤ D.dp γ + D.C → ValuationGeHeightMulRadius v ρ (11 / 12 * n - lg C₂ n) (d γ)) ∧
  ∀ k (N : ℚ), D.HasSupportDepthGe n k → D.Z N k →
    ValuationGeHeightMulRadius v ρ (11 / 12 * min N (11 / 6 * n) - lg C₂ n) (k.sum fun γ c => c • d γ) ∧
    ValuationGeHeightMulRadius v ρ (5 / 6 * min N (11 / 4 * n) - lg C₂ n) (k.sum fun γ c => c • d γ ^ 2)

end Loc
end G
end PadicSections
