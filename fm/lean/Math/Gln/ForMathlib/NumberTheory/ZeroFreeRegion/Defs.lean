import Gln.ForMathlib.Complements

open Complex Set
open scoped ArithmeticFunction.vonMangoldt

namespace Science.ZeroFreeRegion

noncomputable def ell (Q t : ℝ) : ℝ := Real.log (Q * (|t| + 2))

def region (c Q : ℝ) : Set ℂ := {s | 1 - c / ell Q s.im ≤ s.re}

structure IsLFunction (θ A D Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ) : Prop where
  one_le : 1 ≤ Q
  delta_le : δ ≤ 1
  analytic : AnalyticOnNhd ℂ E {s | θ < s.re}
  growth : ∀ s : ℂ, θ < s.re → s.re ≤ 2 → ‖E s‖ ≤ (Q * (|s.im| + 2)) ^ A
  coeff : ∀ n, ‖b n‖ ≤ D * Λ n
  eq_exp : ∀ s : ℂ, 1 < s.re →
    E s = (s - 1) ^ δ * exp (LSeries (fun n => b n / (Real.log n : ℂ)) s)

def ZeroFree (c Q : ℝ) (E : ℂ → ℂ) : Prop := ∀ s ∈ region c Q, E s ≠ 0

structure ExceptionalZero (c Q : ℝ) (E : ℂ → ℂ) (β : ℝ) : Prop where
  mem : (β : ℂ) ∈ region c Q
  zero : E β = 0
  simple : deriv E β ≠ 0
  unique : ∀ s ∈ region c Q, E s = 0 → s = β

end Science.ZeroFreeRegion
