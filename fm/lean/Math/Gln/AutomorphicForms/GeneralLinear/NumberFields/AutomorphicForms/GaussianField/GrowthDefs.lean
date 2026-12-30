import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps

open NumberField Filter Complex RamanujanSelberg MeasureTheory

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
variable {k : Type} [Field k] [NumberField k] (S : Finset (Pl k))

def IsEntirePartialLFunction₃ (α : Sys k) (Λ : ℂ → ℂ) : Prop := Differentiable ℂ Λ ∧ IsEuler S (fun v => eulerFactorPolynomial (α v)) Λ
def IsCuspidalSystemOfRank (M : ℕ) (α : Sys k) : Prop := ∃ f : Form k, f.n = M ∧ Par f S α
structure AnalyticConductorGrowth (c : Sys k → ℝ → ℝ) : Prop where
  one : ∀ α y, 1 ≤ c α y
  slow : ∀ M ≥ 2, ∃ C : ℝ, ∀ α, IsCuspidalSystemOfRank S M α → ∀ y y', |y' - y| ≤ 1 → c α y' ≤ C * c α y
  poly : ∀ M ≥ 2, ∀ α, IsCuspidalSystemOfRank S M α → ∃ (C : ℝ) (N : ℕ), ∀ y, c α y ≤ C * (1 + |y|) ^ N
  low : ∀ M ≥ 2, ∀ j ≥ 2, Even j → ∃ C : ℝ, ∀ α, IsCuspidalSystemOfRank S M α → ∃ L, Arcs.IsStd (Local.lr α) L ∧
    ∀ y, ∃ y' : ℝ, |y' - y| ≤ 1 ∧ c α y ^ j ≤ C * ‖L (1 / 2 - (j : ℕ) + y' * I)‖
  lowS : ∀ M ≥ 2, ∀ j ≥ 2, Even j → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ α, IsCuspidalSystemOfRank S M α → ∃ Λ, IsEntirePartialLFunction₃ S α Λ ∧
    ∀ y : ℝ, volume {t ∈ Set.Icc y (y + 1) | C * ‖Λ (1 / 2 - (j : ℕ) + (t : ℝ) * I)‖ < c α y ^ j} ≤ ENNReal.ofReal ε
  pair : ∀ M n a, n < M → IsCuspidalSystemOfRank S n a → ∃ b : ℝ, ∀ R : ℝ, ∃ C : ℝ, ∀ α, IsCuspidalSystemOfRank S M α → ∃ Λ, IsEntirePartialLFunction₃ S (fun v => ten (a v) (α v)) Λ ∧
    ∀ x y : ℝ, |x| ≤ R → ‖Λ (x + y * I)‖ ≤ C * c α y ^ (n * |x| + b)
def St_growth : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ S₀ : Finset (Pl k), ∀ S ⊇ S₀, ∃ c, AnalyticConductorGrowth S c

end GeneralLinearForms.NoTransfers
