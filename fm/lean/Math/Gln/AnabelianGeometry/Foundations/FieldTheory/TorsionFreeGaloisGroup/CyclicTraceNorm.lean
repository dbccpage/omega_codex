import Mathlib

namespace PadicSections
namespace G

open Finset

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem algEquiv_pow_succ_apply (σ : A ≃ₐ[E] A) (j : ℕ) (x : A) :
    (σ ^ (j + 1)) x = σ ((σ ^ j) x) := by
  rw [pow_succ', AlgEquiv.mul_apply]

theorem algEquiv_pow_apply_eq_self_of_fixed (σ : A ≃ₐ[E] A) {f : A} (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f
  | 0 => by simp
  | j + 1 => by rw [algEquiv_pow_succ_apply, algEquiv_pow_apply_eq_self_of_fixed σ hf j, hf]

theorem sum_range_shift_of_eq {M : Type} [AddCommMonoid M] (f : ℕ → M) (q : ℕ) (h : f q = f 0) :
    ∑ j ∈ range q, f (j + 1) = ∑ j ∈ range q, f j := by
  cases q with
  | zero => simp
  | succ n => rw [sum_range_succ, sum_range_succ' f, h]

theorem prod_range_shift_of_eq {M : Type} [CommMonoid M] (f : ℕ → M) (q : ℕ) (h : f q = f 0) :
    ∏ j ∈ range q, f (j + 1) = ∏ j ∈ range q, f j := by
  cases q with
  | zero => simp
  | succ n => rw [prod_range_succ, prod_range_succ' f, h]

def CyclicPowerTrace (σ : A ≃ₐ[E] A) (q : ℕ) (x : A) : A := ∑ j ∈ range q, (σ ^ j) x

def CyclicPowerNorm (σ : A ≃ₐ[E] A) (q : ℕ) (x : A) : A := ∏ j ∈ range q, (σ ^ j) x

def WeightedCyclicResolvent (σ : A ≃ₐ[E] A) (q : ℕ) (w x : A) : A := ∑ j ∈ range q, w ^ j * (σ ^ j) x

variable {σ : A ≃ₐ[E] A} {q : ℕ}

theorem cyclicPowerTrace_fix (hq : σ ^ q = 1) (x : A) : σ (CyclicPowerTrace σ q x) = CyclicPowerTrace σ q x := by
  unfold CyclicPowerTrace
  rw [map_sum]
  simp_rw [← algEquiv_pow_succ_apply]
  exact sum_range_shift_of_eq (fun j => (σ ^ j) x) q (by simp [hq])

theorem cyclicPowerNorm_fix (hq : σ ^ q = 1) (x : A) : σ (CyclicPowerNorm σ q x) = CyclicPowerNorm σ q x := by
  unfold CyclicPowerNorm
  rw [map_prod]
  simp_rw [← algEquiv_pow_succ_apply]
  exact prod_range_shift_of_eq (fun j => (σ ^ j) x) q (by simp [hq])

theorem weightedCyclicResolvent_fix (hq : σ ^ q = 1) {w : A} (hw : σ w = w) (hwq : w ^ q = 1) (x : A) :
    σ (WeightedCyclicResolvent σ q w x) * w = WeightedCyclicResolvent σ q w x := by
  unfold WeightedCyclicResolvent
  rw [map_sum, sum_mul]
  have : ∀ j ∈ range q, σ (w ^ j * (σ ^ j) x) * w = w ^ (j + 1) * (σ ^ (j + 1)) x := by
    intro j _
    rw [map_mul, map_pow, hw, algEquiv_pow_succ_apply, pow_succ]
    ring
  rw [sum_congr rfl this]
  exact sum_range_shift_of_eq (fun j => w ^ j * (σ ^ j) x) q (by simp [hq, hwq])

theorem cyclicPowerTrace_mul {f : A} (hf : σ f = f) (x : A) : CyclicPowerTrace σ q (f * x) = f * CyclicPowerTrace σ q x := by
  unfold CyclicPowerTrace
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, algEquiv_pow_apply_eq_self_of_fixed σ hf j]

theorem cyclicPowerNorm_pow (x : A) (n : ℕ) : CyclicPowerNorm σ q (x ^ n) = CyclicPowerNorm σ q x ^ n := by
  unfold CyclicPowerNorm
  rw [← prod_pow]
  exact prod_congr rfl fun j _ => map_pow _ _ _

end G
end PadicSections
