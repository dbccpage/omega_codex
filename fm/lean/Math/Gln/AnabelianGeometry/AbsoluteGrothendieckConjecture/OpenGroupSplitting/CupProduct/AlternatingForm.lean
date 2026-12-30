import Mathlib

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle

variable {V K : Type} [Field K] {g : ℕ}

def cup_B (α β : Fin g → V) (ψ ψ' : V → K) : K := ∑ i, (ψ (α i) * ψ' (β i) - ψ (β i) * ψ' (α i))

theorem cup_B_left (α β : Fin g → V) (S : Set (V → K)) (ψ' : V → K)
    (h : ∀ x ∈ S, cup_B α β x ψ' = 0) : ∀ x ∈ Submodule.span K S, cup_B α β x ψ' = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [cup_B]
  | add x z _ _ h1 h2 =>
    have e : cup_B α β (x + z) ψ' = cup_B α β x ψ' + cup_B α β z ψ' := by
      simp only [cup_B, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1, h2, add_zero]
  | smul a x _ h1 =>
    have e : cup_B α β (a • x) ψ' = a * cup_B α β x ψ' := by
      simp only [cup_B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1, mul_zero]

theorem cup_B_right (α β : Fin g → V) (S : Set (V → K)) (ψ : V → K)
    (h : ∀ y ∈ S, cup_B α β ψ y = 0) : ∀ y ∈ Submodule.span K S, cup_B α β ψ y = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp [cup_B]
  | add x z _ _ h1 h2 =>
    have e : cup_B α β ψ (x + z) = cup_B α β ψ x + cup_B α β ψ z := by
      simp only [cup_B, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1, h2, add_zero]
  | smul a x _ h1 =>
    have e : cup_B α β ψ (a • x) = a * cup_B α β ψ x := by
      simp only [cup_B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1, mul_zero]

theorem cup_B_span (α β : Fin g → V) (S : Set (V → K)) (h : ∀ x ∈ S, ∀ y ∈ S, cup_B α β x y = 0) :
    ∀ x ∈ Submodule.span K S, ∀ y ∈ Submodule.span K S, cup_B α β x y = 0 := by
  intro x hx y hy
  refine cup_B_right α β S x (fun y' hy' => ?_) y hy
  exact cup_B_left α β S y' (fun x' hx' => h x' hx' y' hy') x hx

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
