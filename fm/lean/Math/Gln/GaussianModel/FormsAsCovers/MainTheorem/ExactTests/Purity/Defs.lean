import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Statement

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter FormsAsCovers.Tests
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (rename)
variable {P : Type} [Divisors P]

structure IsPureBase (z V : P → ℝ) (Z₀ : P × ℝ → ℝ) : Prop where
  convex : IsConvex Z₀
  nonneg : 0 ≤ Z₀
  le : ∃ C, ∀ x, 0 < V x.1 → Z₀ x ≤ C * (z x.1 + max (-x.2) 0)

def Class.IsPureLow (ζ : Class P) (z V : P → ℝ) (H Z Z₀ : P × ℝ → ℝ) (κ : TheoryConstantsCost) (m : ℕ) : Prop :=
  ∃ B > 0, ∀ (l : ℕ) (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ C : Y → ℝ, IsConvex (-C) →
    (∀ y, 0 < C y → (σ y).2 + z (σ y).1 < V (σ y).1 ∧ l * z (σ y).1 < V (σ y).1) → ∀ᶠ T in (whole Y).rich, Fit κ T →
      ∀ R ≥ (1 : ℝ), ∀ n ≥ (1 : ℝ), R • T.H - (H + Z + n • Z₀) ∘ σ ∈ T.Nef → ∀ R₀ ≥ (1 : ℝ), R₀ • T.H - (fun y => H ((σ y).1, 0)) ∈ T.Nef →
        ∀ t > 0, T.Dom t (Near.Line.pt ∘ σ) → ∀ ε > 0, ∀ᶠ j in atTop, ∀ ⦃c c' χ M⦄, T.IsTest (fun _ => True) c' χ → T.IsTest (T.LiesOn C) c χ →
          T.LiesOn C M → T.LiesOn (fun y => z (σ y).1) M →
            |T.op (rename (· ∘ σ) (ζ.line V j)) χ M| ≤ (B * (R₀ ^ m * t + R ^ (m + 1) * Real.exp (-l / 4) / n) + ε) * c * T.mass M

end FormsAsCovers.Summit.Exact
