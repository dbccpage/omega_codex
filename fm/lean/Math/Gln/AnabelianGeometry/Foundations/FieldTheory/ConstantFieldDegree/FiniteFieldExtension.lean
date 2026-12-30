import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable (ka Om : Type) [Field ka] [Finite ka] [Field Om] [Algebra ka Om]

omit [Finite ka] in
theorem absDegFin_pow_eq [Fintype ka] (n : ℕ) (x : Om) :
    (FiniteField.frobeniusAlgHom ka Om ^ n) x = x ^ (Nat.card ka ^ n) := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]

def absDegE (n : ℕ) : IntermediateField ka Om where
  carrier := {x | x ^ (Nat.card ka ^ n) = x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_pow, ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have := Fintype.ofFinite ka
    rw [← absDegFin_pow_eq] at *
    rw [map_add, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact zero_pow (pow_ne_zero _ Nat.card_pos.ne')
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_ofPred_eq]
    rw [← map_pow]
    congr 1
    have := Fintype.ofFinite ka
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_pow n c
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [inv_pow, ha]

theorem absDegE_mem {n : ℕ} {x : Om} : x ∈ absDegE ka Om n ↔ x ^ (Nat.card ka ^ n) = x :=
  Iff.rfl

theorem absDegE_le {m n : ℕ} (h : m ∣ n) : absDegE ka Om m ≤ absDegE ka Om n := by
  intro x hx
  rw [absDegE_mem] at *
  obtain ⟨k, rfl⟩ := h
  have := Fintype.ofFinite ka
  rw [← absDegFin_pow_eq] at *
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, AlgHom.mul_apply, hx, ih]

end G
end PadicSections

end
