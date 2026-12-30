import Mathlib

set_option autoImplicit false

open Filter MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound

def SizeLE {σ : Type} (s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∀ μ, |P.coeff μ| ≤ 2 ^ s

variable {p : ℕ} [Fact p.Prime]

def IsFree {σ : Type} (t : σ → ℂ_[p]) (s ρ : ℕ) : Prop :=
  ∀ P : MvPolynomial σ ℤ, P ≠ 0 → SizeLE s P → ((p : ℝ) ^ ρ)⁻¹ ≤ ‖aeval t P‖

structure Approximation {n : ℕ} (x : Fin n → ℂ_[p]) where
  filter : Ultrafilter ℕ
  scale : ℕ → ℕ
  free : Finset (Fin n)
  exponent : ℕ
  point : ℕ → Fin n → ℂ_[p]
  equation : ℕ → Fin n → MvPolynomial (Option free) ℤ
  size : ℕ → ℕ
  le_atTop : (filter : Filter ℕ) ≤ atTop
  tendsto_scale : Tendsto scale filter atTop
  size_pow_le : ∀ C : ℕ, ∀ᶠ j in filter, size j ^ C ≤ scale j
  free_nonempty : free.Nonempty
  isFree : ∀ᶠ j in filter, IsFree (fun i : free => x i) (scale j) (scale j ^ exponent)
  point_of_mem_free : ∀ j, ∀ i ∈ free, point j i = x i
  point_mem_closure : ∀ j i, point j i ∈ closure (Subfield.closure (Set.range x) : Set ℂ_[p])
  norm_sub_lt_one : ∀ j i, ‖point j i - x i‖ < 1
  norm_sub_le : ∀ C : ℕ, ∀ᶠ j in filter, ∀ i, ‖point j i - x i‖ ≤ ((p : ℝ) ^ scale j ^ C)⁻¹
  sizeLE_equation : ∀ᶠ j in filter, ∀ i, SizeLE (size j) (equation j i)
  aeval_equation : ∀ᶠ j in filter, ∀ i,
    aeval (fun o : Option free => o.elim (point j i) fun a => x a) (equation j i) = 0
  le_norm_pderiv : ∀ᶠ j in filter, ∀ i, ((p : ℝ) ^ scale j ^ exponent)⁻¹ ≤
    ‖aeval (fun o : Option free => o.elim (point j i) fun a => x a) (pderiv none (equation j i))‖

def ExistsApproximation : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (x : Fin n → ℂ_[p]) (i : Fin n), (∀ a, ‖x a‖ ≤ 1) →
    Transcendental ℚ (x i) → ∃ A : Approximation x, i ∈ A.free

end MainClauses.AnabelianReciprocity.ProP.Bound
