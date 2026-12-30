import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.LowDegree

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R]

structure CoefficientRingHypotheses (R : Type) [CommRing R] (q : ℕ) (c : R) : Prop where
  q3 : 3 ≤ q
  cu : IsUnit c
  c1u : IsUnit (c - 1)
  fr1 : (X - C (1 : R)) ^ q = X ^ q - C 1
  auxCountIdentity : (X - C c) ^ q = X ^ q - C c
  neg1 : (-1 : R) ^ (q - 1) = 1
  cq : c ^ (q - 1) = 1

def ContractLetter (q a b e : ℕ) (c : R) (P : R[X]) : R[X] :=
  contract q (X ^ a * (X - C 1) ^ b * (X - C c) ^ e * P)

def SpanXXSq (R : Type) [CommRing R] : Submodule R R[X] := Submodule.span R {X, X ^ 2}

theorem mem_spanXXSq_iff {x : R[X]} : x ∈ SpanXXSq R ↔ ∃ α β : R, x = C α * X + C β * X ^ 2 := by
  unfold SpanXXSq
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨α, β, h⟩; exact ⟨α, β, by rw [← h, smul_eq_C_mul, smul_eq_C_mul]⟩
  · rintro ⟨α, β, h⟩; exact ⟨α, β, by rw [h, smul_eq_C_mul, smul_eq_C_mul]⟩

theorem C_mul_X_add_C_mul_X_sq_mem_spanXXSq (α β : R) : C α * X + C β * X ^ 2 ∈ SpanXXSq R :=
  mem_spanXXSq_iff.2 ⟨α, β, rfl⟩

theorem X_mul_X_sub_C_mem_spanXXSq (w : R) : X * (X - C w) ∈ SpanXXSq R :=
  mem_spanXXSq_iff.2 ⟨-w, 1, by simp only [map_neg, map_one]; ring⟩

theorem natDegree_le_two_and_coeff_zero_of_mem_spanXXSq {x : R[X]} (hx : x ∈ SpanXXSq R) : x.natDegree ≤ 2 ∧ x.coeff 0 = 0 := by
  obtain ⟨α, β, rfl⟩ := mem_spanXXSq_iff.1 hx
  constructor
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
  · simp

theorem natDegree_X_pow_mul_X_sub_C_pow_mul_le (q a b e : ℕ) (c : R) :
    (X ^ a * (X - C 1) ^ b * (X - C c) ^ e : R[X]).natDegree ≤ a + b + e := by
  refine natDegree_mul_le.trans ?_
  refine add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le a)
    ((natDegree_pow_le_of_le _ (natDegree_X_sub_C_le _)).trans (by simp))))
    ((natDegree_pow_le_of_le _ (natDegree_X_sub_C_le _)).trans (by simp))

theorem coeff_zero_mul_eq_zero_of_right (H : R[X]) {x : R[X]} (hx : x.coeff 0 = 0) : (H * x).coeff 0 = 0 := by
  rw [mul_coeff_zero, hx, mul_zero]

theorem contractLetter_mem_spanXXSq {q a b e : ℕ} (c : R) (hq : 1 ≤ q) (ha : a < q) (hb : b < q) (he : e < q)
    {x : R[X]} (hx : x ∈ SpanXXSq R) : ContractLetter q a b e c x ∈ SpanXXSq R := by
  obtain ⟨hd, h0⟩ := natDegree_le_two_and_coeff_zero_of_mem_spanXXSq hx
  unfold ContractLetter
  rw [contract_eq_of_natDegree_lt_three_mul (by omega) (coeff_zero_mul_eq_zero_of_right _ h0)]
  · exact C_mul_X_add_C_mul_X_sq_mem_spanXXSq _ _
  · refine natDegree_mul_le.trans_lt ?_
    have := natDegree_X_pow_mul_X_sub_C_pow_mul_le q a b e c
    omega

theorem contractLetter_mem_spanXXSq_of_natDegree_le_three {q a b e : ℕ} (c : R) (hq : 1 ≤ q) (ha : 1 ≤ a) (hd3 : a + b + e + 3 < 3 * q)
    {x : R[X]} (hx : x.natDegree ≤ 3) : ContractLetter q a b e c x ∈ SpanXXSq R := by
  unfold ContractLetter
  have h0 : (X ^ a * (X - C 1) ^ b * (X - C c) ^ e * x).coeff 0 = 0 := by
    rw [mul_coeff_zero, mul_coeff_zero, mul_coeff_zero, coeff_X_pow]
    simp only [ite_mul, one_mul, zero_mul]
    rw [if_neg (by omega)]
  rw [contract_eq_of_natDegree_lt_three_mul (by omega) h0]
  · exact C_mul_X_add_C_mul_X_sq_mem_spanXXSq _ _
  · refine natDegree_mul_le.trans_lt ?_
    have := natDegree_X_pow_mul_X_sub_C_pow_mul_le q a b e c
    omega

end Hzk
end G
end PadicSections
