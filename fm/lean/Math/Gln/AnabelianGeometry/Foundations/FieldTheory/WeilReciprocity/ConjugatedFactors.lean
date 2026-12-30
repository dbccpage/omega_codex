import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.PeriodicProducts

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPowerPeriod

open ChebotarevFiniteFieldSplit FrobeniusOrbitProductShift

variable {A : Type} [Field A]

def tt (q : ℕ) (w₀ : A) (w₁ : Option A) (a : A) (j i : ℕ) : A :=
  fz (w₀ ^ (q ^ j)) (w₁.map fun w => w ^ (q ^ j)) (a ^ (q ^ i))

theorem pow_pow_add_period_eq (q d : ℕ) (a : A) (h : a ^ (q ^ d) = a) (n : ℕ) :
    a ^ (q ^ (n + d)) = a ^ (q ^ n) := by
  rw [pow_add, mul_comm, pow_mul, h]

theorem pow_pow_pow_pow_eq_pow_pow_add₂ (q : ℕ) (a : A) (i j : ℕ) : (a ^ (q ^ i)) ^ (q ^ j) = a ^ (q ^ (i + j)) := by
  rw [← pow_mul, ← pow_add]

theorem fz_pow_prime_pow_pow (p : ℕ) [Fact p.Prime] [CharP A p] (f j : ℕ) (w₀ : A) (w₁ : Option A) (z : A) :
    fz w₀ w₁ z ^ ((p ^ f) ^ j) =
      fz (w₀ ^ ((p ^ f) ^ j)) (w₁.map fun w => w ^ ((p ^ f) ^ j)) (z ^ ((p ^ f) ^ j)) := by
  rw [← pow_mul]; exact fz_pow p (f * j) w₀ w₁ z

theorem u_pow (p : ℕ) [Fact p.Prime] [CharP A p] (f d : ℕ) (w₀ : A) (w₁ : Option A) (a : A)
    (ha : a ^ ((p ^ f) ^ d) = a) (j : ℕ) :
    (∏ i ∈ Finset.range d, fz w₀ w₁ (a ^ ((p ^ f) ^ i))) ^ ((p ^ f) ^ j) =
      ∏ i ∈ Finset.range d, tt (p ^ f) w₀ w₁ a j i := by
  rw [← Finset.prod_pow]
  have e1 : ∀ i, fz w₀ w₁ (a ^ ((p ^ f) ^ i)) ^ ((p ^ f) ^ j) = tt (p ^ f) w₀ w₁ a j (i + j) := by
    intro i
    rw [fz_pow_prime_pow_pow, pow_pow_pow_pow_eq_pow_pow_add₂]; rfl
  simp only [e1]
  exact prod_shift (tt (p ^ f) w₀ w₁ a j) d
    (fun n => by unfold tt; rw [pow_pow_add_period_eq _ _ a ha]) j

theorem Ph_pow_pow_eq_prod_tt (p : ℕ) [Fact p.Prime] [CharP A p] (f s : ℕ) (w₀ : A) (w₁ : Option A) (a : A)
    (h0 : w₀ ^ ((p ^ f) ^ s) = w₀) (h1 : ∀ w ∈ w₁, w ^ ((p ^ f) ^ s) = w) (i : ℕ) :
    FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a ^ ((p ^ f) ^ i) = ∏ j ∈ Finset.range s, tt (p ^ f) w₀ w₁ a j i := by
  unfold FrobeniusConjugateProduct
  rw [← Finset.prod_pow]
  have e1 : ∀ j, fz (w₀ ^ ((p ^ f) ^ j)) (w₁.map fun w => w ^ ((p ^ f) ^ j)) a ^ ((p ^ f) ^ i) =
      tt (p ^ f) w₀ w₁ a (j + i) i := by
    intro j
    rw [fz_pow_prime_pow_pow, pow_pow_pow_pow_eq_pow_pow_add₂, Option.map_map]
    unfold tt
    congr 2
    funext w
    simp [Function.comp, pow_pow_pow_pow_eq_pow_pow_add₂]
  simp only [e1]
  apply prod_shift (fun j => tt (p ^ f) w₀ w₁ a j i) s
  intro n
  unfold tt
  rw [pow_pow_add_period_eq _ _ w₀ h0]
  congr 1
  cases w₁ with
  | none => rfl
  | some w => simp [pow_pow_add_period_eq _ _ w (h1 w rfl)]

end FrobeniusPowerPeriod
end G
end PadicSections
