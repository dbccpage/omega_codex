import Gln.AbelianVarieties.EffectiveTheta.Theta.Parts
import Gln.AbelianVarieties.ThetaFunctions.Exponential.AbelianVariety

namespace ThetaBound

open NumberField Height Matrix Module Real AbelianVarietyPoints

def VarietyAt (g M d D A : ℕ) : Prop :=
  ∀ (K : Fld) [NumberField K] (X : AbVar K) (S : Finset (FinitePrime₃ K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ AdditivePoints₂ X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, GoodAt X w) → IsExp (U := U) t u →
    ∃ (L : Fld) (_ : NumberField L) (z : NullPoint (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def Passage : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  ThetaAt (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → VarietyAt g M d (D (g + M + d)) (D (g + M + d) * A)

def PolarisedAt (g M d k D A : ℕ) : Prop :=
  ∀ (K : Fld) [NumberField K] (X : AbVar K) (S : Finset (FinitePrime₃ K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ AdditivePoints₂ X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, GoodAt X w) → IsExp (U := U) t u → AnalyticThetaSeries.K.InSiegelHalfSpace₂ Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : Fld) (_ : NumberField L) (z : NullPoint (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def PolarisedHeightFromThetaHeight : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  ThetaAt g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    PolarisedAt g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def AllLinear : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, VarietyAt g M d D A

def AllEffective : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, VarietyAt g (M g) d (D g d) (D g d)

end ThetaBound
