import Mathlib

open Filter Topology

namespace AbsoluteGrothendieck

def abA4Hyp {K P : Type} [NormedField K] {h : ℕ} (r : ℝ) (N : ℕ) (π : P → (Fin h → K))
    (fib : (Fin h → K) → Finset P) (f : P → K) (c : ℕ → (Fin h → ℕ) → K)
    (a : ℕ → (Fin h → K) → K) : Prop :=
  0 < r ∧
  (∀ y x, x ∈ fib y ↔ π x = y) ∧
  (∀ x, ‖π x‖ ≤ r) ∧
  (∀ y, ‖y‖ ≤ r → (fib y).card = N) ∧
  (∀ k ≤ N, Tendsto (fun α => ‖c k α‖ * r ^ (∑ j, α j)) cofinite (𝓝 0)) ∧
  (∀ k ≤ N, ∀ y, ‖y‖ ≤ r → HasSum (fun α => c k α * ∏ j, y j ^ α j) (a k y)) ∧
  (∀ y, ‖y‖ ≤ r → ∀ k ≤ N,
    (∏ x ∈ fib y, (Polynomial.X - Polynomial.C (f x))).coeff (N - k) = a k y)

def nonarchimedeanSchwarzLemma : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] (P : Type) (h : ℕ) (r B : ℝ) (N i : ℕ) (π : P → (Fin h → K))
    (fib : (Fin h → K) → Finset P) (f : P → K) (c : ℕ → (Fin h → ℕ) → K)
    (a : ℕ → (Fin h → K) → K),
    abA4Hyp r N π fib f c a →
    (∀ k ≤ N, ∀ α : Fin h → ℕ, ∑ j, α j < k * (i + 1) → c k α = 0) →
    (∀ x, ‖f x‖ ≤ B) →
    ∀ x, ‖f x‖ ≤ B * (‖π x‖ / r) ^ (i + 1)

def schwarzLemmaExample : Prop :=
  ∀ i : ℕ, ∃ (P : Type) (π : P → (Fin 1 → PadicComplex 2))
    (fib : (Fin 1 → PadicComplex 2) → Finset P) (f : P → PadicComplex 2)
    (c : ℕ → (Fin 1 → ℕ) → PadicComplex 2) (a : ℕ → (Fin 1 → PadicComplex 2) → PadicComplex 2),
    abA4Hyp 1 2 π fib f c a ∧ (∀ k ≤ 2, ∀ α : Fin 1 → ℕ, ∑ j, α j < k * (i + 1) → c k α = 0) ∧
    (∀ x, ‖f x‖ ≤ 1) ∧ ∃ x x', π x = π x' ∧ f x ≠ f x'

end AbsoluteGrothendieck
