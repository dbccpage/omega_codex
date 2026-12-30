import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.HeightsAndLattices

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable {O R W : Type} [CommRing O] [CommRing R] [Algebra O R] (D : D6 O R W)

def mu (t : List (R × R)) : R := (t.map fun s => s.1 * s.2).sum

def D6.TensorTermsInLattice (n : ℤ) (t : List (R × R)) : Prop := ∀ s ∈ t, s.1 ∈ D.Λ n ∧ s.2 ∈ D.Λ n

def D6.Y2 : Prop := ∀ (n : ℕ) (N : ℤ) (t : List (R × R)), D.TensorTermsInLattice n t → mu t ∈ D.B N →
  ∃ k k' : W →₀ O, D.HasSupportDepthGe n k ∧ D.HasSupportDepthGe ⌊2 * n - D.l n⌋₊ k' ∧ D.Z (min N (3 * n) - D.l n) (k + k') ∧
  ∀ (M : Type) [AddCommGroup M] [Module O M] (β : R → R → M),
    (∀ a ∈ D.Λ (n - 2 * D.C), ∀ b ∈ D.Λ (n - 2 * D.C), β a b = β b a ∧ (a ∈ D.B (4 * n) → β a b = 0) ∧
      ∀ (c : O), ∀ a' ∈ D.Λ (n - 2 * D.C), β (c • a + a') b = c • β a b + β a' b) →
    (t.map fun s => β s.1 s.2).sum = k.sum fun γ c => c • β (D.g n γ) (D.g n γ)

def D6.G1 : Prop := ∀ n : ℕ, ∀ s ∈ D.Λ n, D.Gen n 0 (s * s)

def D6.G2 : Prop := ∀ (h : ℤ) (t : List (R × R)), D.TensorTermsInLattice 0 t → mu t ∈ D.B h →
  ∃ c : ℕ, ∀ m : ℕ, c ≤ m → D.Gen (m - c) (2 * m + h) (D.p ^ (2 * m) • mu t)

def D6.LatticeHeightComparison : Prop := ∀ h : ℤ, ∀ s ∈ D.Λ 0 ⊓ D.B h, D.p ^ D.C • s ∈ D.Λ (h - D.C)

def D6.LatticeApproximationDensity : Prop :=
  (∀ s ∈ D.H, ∀ N : ℤ, ∃ (m : ℕ) (s' : R), D.p ^ m • s' ∈ D.Λ 0 ∧ s - s' ∈ D.B N) ∧
  ∀ s ∈ D.H', ∀ N : ℤ, ∃ s' ∈ D.H', s - s' ∈ D.B N ∧
    ∃ c : ℕ, ∀ m : ℕ, D.p ^ m • (D.x * s') ∈ D.Λ (m - c) ⊔ D.B ((3 * m / 2 : ℕ) - c)

def D6.All : Prop := D.IsAdmissibleLatticeData ∧ D.Y2 ∧ D.G1 ∧ D.G2 ∧ D.LatticeHeightComparison ∧ D.LatticeApproximationDensity

def D6.Out {E : Type} [Field E] [Algebra O E] (v : AddValuation E (WithTop ℚ)) (ρ : ℚ) (d : W → E)
    (FF : D.H →ₗ[O] E) (C' : ℕ) : Prop :=
  (∀ (s : D.H) (n : ℤ), s.1 ∈ D.B n → ValuationGeHeightMulRadius v ρ (n - C') (FF s)) ∧
  (∀ (n : ℕ) γ (s : D.H), n ≤ D.dp γ + D.C → s.1 = D.g n γ → ValuationGeHeightMulRadius v ρ (8 / 5 * n - C') (FF s - d γ)) ∧
  (∀ s : D.H, ∀ s' ∈ D.H', s.1 = D.x * s' → FF s = 0) ∧
  ∀ (t : List (D.H × D.H)) (n : ℤ), mu (t.map fun s => (s.1.1, s.2.1)) ∈ D.B n →
    ValuationGeHeightMulRadius v ρ (n - C') (t.map fun s => FF s.1 * FF s.2).sum

def Loc6 : Prop := ∀ (O R W E : Type) [CommRing O] [CommRing R] [Algebra O R] [Field E] [Algebra O E]
  (D : D6 O R W) (v : AddValuation E (WithTop ℚ)) (ρ : ℚ) (d : W → E) (C₂ : ℕ),
  (∀ y : ℕ → E, (∀ n : ℚ, ∀ᶠ i in Filter.atTop, (n : WithTop ℚ) ≤ v (y (i + 1) - y i)) →
    ∃ z, ∀ n : ℚ, ∀ᶠ i in Filter.atTop, (n : WithTop ℚ) ≤ v (y i - z)) →
  D.All → D.ValuationValueCondition v ρ d C₂ → ∃ FF C', D.Out v ρ d FF C'

end Loc
end G
end PadicSections
