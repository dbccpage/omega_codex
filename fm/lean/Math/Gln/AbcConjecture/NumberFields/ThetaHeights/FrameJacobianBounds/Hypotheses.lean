module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def ThetaReduction : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (Characteristic g M))
      (e' : Equiv.Perm (Characteristic g 2)), SiegelSet c τ' ∧ 0 < μ ∧
      (∀ a s, InQuarterClass a s → InQuarterClass (e a) (e' s)) ∧
      (∀ a, ‖thetaConstant M τ a‖ = μ * ‖thetaConstant M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖frameJacobian M τ f‖ = μ ^ frameDegree g * ‖frameJacobian M τ' (e ∘ f)‖

def FrameBoundedIntegralAt (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (Characteristic g M) ℚ),
    P.IsHomogeneous (frameDegree g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ‖MvPolynomial.aeval (thetaConstant M τ) P‖ ≤ C * ‖frameJacobian M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        MvPolynomial.aeval (thetaConstant M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (frameJacobian M τ) (Q (m - j)) * MvPolynomial.aeval (thetaConstant M τ) P ^ j = 0

def FrameBoundedIntegral : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → FrameBoundedIntegralAt g M

end AbcNumberFields.ThetaHeights
