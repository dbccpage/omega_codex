import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.Ideal
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

namespace Ideal

variable {R : Type*} [CommRing R] {t u d : R} {J V V' : Ideal R}

local notation "T" => span (singleton t)
local notation "U" => span (singleton u)
local notation "Δ" => span (singleton d)

local notation "W" => V ⊔ span (singleton (d ^ 3 * t))

theorem mul_inf_le {C K L : Ideal R} (coprime : C ≤ Δ ⊔ K) (le : K * L ≤ J) :
    C * (Δ * L ⊓ J) ≤ Δ * (C * L ⊓ J) := by
  refine mul_le.2 fun c hc _ ⟨mem, hJ⟩ ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_span_singleton_mul.1 mem
  obtain ⟨a, b, hb, rfl⟩ := mem_span_singleton_sup.1 (coprime hc)
  have mem : (a * d + b) * y ∈ J := by
    simpa [add_mul, mul_assoc] using J.add_mem (J.mul_mem_left a hJ) (le (mul_mem_mul hb hy))
  exact mem_span_singleton_mul.2 ⟨_, ⟨mul_mem_mul hc hy, mem⟩, mul_left_comm ..⟩

theorem pow_le_of_reduction [IsNoetherianRing R] {e j m : ℕ} (coprime : T ^ e ≤ U ⊔ Δ ⊔ V)
    (integral : span {d ^ 2 * u} * V' ≤ integralClosure W)
    (large : reductionNumber W (integralClosure W) ≤ j) :
    let η := span {t ^ (4 * e) * (d ^ 2 * u)}
    (η * V') ^ (m + 3 * j) ≤
      (η * V) ^ j ⊔ Δ ^ (3 * m) * (T ^ (4 * e * (m + 3 * j) + m) ⊓ ((η * V) ^ j ⊔ U ^ m)) := by
  have reduction (l : ℕ) : (span {d ^ 2 * u} * V') ^ (l + j) ≤ W ^ l := by
    grw [integral, isReduction_integralClosure.pow_add_eq large, mul_le_left]
  simp only [← span_singleton_mul_span_singleton, ← span_singleton_pow] at reduction ⊢
  set η := T ^ (4 * e) * (Δ ^ 2 * U)
  set N := (η * V) ^ j
  set J := N ⊔ U ^ m
  let C := T ^ (4 * e * (m + 2 * j))
  let Z := η ^ j * (Δ ^ 2 * U * V') ^ (j + m + j)
  let L := η ^ j * T ^ m
  have pole := calc Z
    _ ≤ η ^ j * (V ^ j ⊔ (Δ ^ 3 * T) ^ m) := by grw [← sup_pow_add_le_pow_sup_pow, ← reduction]
    _ = N ⊔ Δ ^ (3 * m) * L := by rw [mul_sup, ← mul_pow, mul_pow _ T, ← pow_mul, mul_left_comm]
  have order := calc Z
    _ ≤ (Δ ^ 2 * U * V') ^ m := mul_le_right.trans (pow_le_pow_right (by omega))
    _ ≤ U ^ m := by grw [mul_le_left, mul_le_right]
    _ ≤ J := le_sup_right
  have bezout := calc C
    _ ≤ (T ^ e) ^ (m + 3 * m + j) := (pow_le_pow_right (by lia)).trans_eq (pow_mul ..)
    _ ≤ U ^ m ⊔ Δ ^ (3 * m) ⊔ V ^ j := by
      grw [coprime, sup_pow_add_le_pow_sup_pow, sup_pow_add_le_pow_sup_pow]
    _ = Δ ^ (3 * m) ⊔ (V ^ j ⊔ U ^ m) := by ac_rfl
  have divide : C * (Δ ^ (3 * m) * L ⊓ J) ≤ Δ ^ (3 * m) * (C * L ⊓ J) := by
    rw [span_singleton_pow d] at bezout ⊢
    refine mul_inf_le bezout ?_
    grw [sup_mul, mul_le_left (I := U ^ m), show L ≤ η ^ j from mul_le_left, ← mul_pow, mul_comm V]
  have power : C * L = T ^ (4 * e * (m + 3 * j) + m) * (Δ ^ 2 * U) ^ j := by ring
  calc (η * V') ^ (m + 3 * j) = V' ^ j * (C * Z) := by ring
    _ ≤ C * ((N ⊔ Δ ^ (3 * m) * L) ⊓ J) := by grw [mul_le_right, le_inf pole order]
    _ = C * N ⊔ C * (Δ ^ (3 * m) * L ⊓ J) := by rw [sup_inf_assoc_of_le _ le_sup_left, mul_sup]
    _ ≤ _ := by grw [mul_le_right (J := N), divide, power, mul_le_left (I := T ^ _)]

end Ideal
