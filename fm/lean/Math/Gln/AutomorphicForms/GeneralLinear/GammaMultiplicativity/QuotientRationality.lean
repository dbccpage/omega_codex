import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EntireFunctionLemmas

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity

def pd (q : ℝ) : ℂ := 2 * Real.pi * I / Real.log q
def QuotientLaurentOnBothSides (q : ℝ) (A B : ℂ → ℂ) : Prop := 1 < q ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧ A ≠ 0 ∧ B ≠ 0 ∧ ∃ (f f' : ℂ → ℂ) (K K' : ℕ) (r : ℝ), 0 < r ∧
  DifferentiableOn ℂ f (ball 0 r) ∧ DifferentiableOn ℂ f' (ball 0 r) ∧ (∀ s : ℂ, ‖(q : ℂ) ^ s‖ < r → f ((q : ℂ) ^ s) * B s = ((q : ℂ) ^ s) ^ K * A s) ∧
  ∀ s : ℂ, ‖(q : ℂ) ^ (-s)‖ < r → f' ((q : ℂ) ^ (-s)) * A s = ((q : ℂ) ^ (-s)) ^ K' * B s

def EntireQuotientPeriodic : Prop := ∀ q A B, QuotientLaurentOnBothSides q A B → ∀ s, A (s + pd q) * B s = A s * B (s + pd q)
def PeriodicQuotientOrderShift : Prop := ∀ (A B : ℂ → ℂ) (p : ℂ), Differentiable ℂ A → Differentiable ℂ B → (∀ s, A (s + p) * B s = A s * B (s + p)) →
  ∀ (s : ℂ) (k : ℤ), analyticOrderAt A (s + k * p) + analyticOrderAt B s = analyticOrderAt A s + analyticOrderAt B (s + k * p)
def ExistsPolynomialDominatingOrder : Prop := ∀ (q : ℝ) (B : ℂ → ℂ) (T : Set ℂ), 1 < q → Differentiable ℂ B → B ≠ 0 → IsCompact T →
  ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ s ∈ T, analyticOrderAt B s ≤ analyticOrderAt (fun s => Q.eval ((q : ℂ) ^ (-s))) s
def ExistsDenominatorPolynomial : Prop := ∀ q A B, QuotientLaurentOnBothSides q A B → ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ s, analyticOrderAt B s ≤ analyticOrderAt (fun s => Q.eval ((q : ℂ) ^ (-s)) * A s) s
def EntireQuotientIsLaurentPolynomial : Prop := ∀ q A B (Q : ℂ[X]) (E : ℂ → ℂ), QuotientLaurentOnBothSides q A B → Differentiable ℂ E → (∀ s, Q.eval ((q : ℂ) ^ (-s)) * A s = E s * B s) →
  ∃ (P : ℂ[X]) (N : ℕ), ∀ s, ((q : ℂ) ^ (-s)) ^ N * E s = P.eval ((q : ℂ) ^ (-s))
def St_rat : Prop := ∀ q A B, QuotientLaurentOnBothSides q A B → ∃ P Q : ℂ[X], P ≠ 0 ∧ Q ≠ 0 ∧ ∀ s, Q.eval ((q : ℂ) ^ (-s)) * A s = P.eval ((q : ℂ) ^ (-s)) * B s

end GeneralLinearForms.GammaMultiplicativity
