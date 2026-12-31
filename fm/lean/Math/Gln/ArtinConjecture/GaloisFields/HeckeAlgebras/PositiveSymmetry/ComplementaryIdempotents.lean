import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry

section ring
variable {R : Type} [Ring R] {E P : R}

structure IsComplementaryIdempotents (E P : R) : Prop where
  hE : E * E = E
  hP : P * P = P
  hEP : E * P = 0
  hPE : P * E = 0
  hsum : E + P = 1

variable (h : IsComplementaryIdempotents E P)
include h

lemma IsComplementaryIdempotents.EP' (a : R) : E * (P * a) = 0 := by rw [← mul_assoc, h.hEP, zero_mul]
lemma IsComplementaryIdempotents.PE' (a : R) : P * (E * a) = 0 := by rw [← mul_assoc, h.hPE, zero_mul]
lemma IsComplementaryIdempotents.P_eq : P = 1 - E := by rw [← h.hsum]; abel

lemma IsComplementaryIdempotents.comm_P {m : R} (hm : m * E = E * m) : m * P = P * m := by
  rw [h.P_eq, mul_sub, sub_mul, mul_one, one_mul, hm]

lemma IsComplementaryIdempotents.block_mul_block_eq_one_sub {j j' : R} (hjj : j * j' = 1) :
    (E + P * j * P) * (E + P * j' * P) = 1 - (P * j * E) * (j' * P) := by
  have e1 : E * (P * j' * P) = 0 := by simp only [mul_assoc, h.EP']
  have e2 : P * j * P * E = 0 := by simp only [mul_assoc, h.hPE, mul_zero]
  have e3 : P * j * P * (P * j' * P) = P - (P * j * E) * (j' * P) := by
    have : P * j * P * (P * j' * P) = P * j * P * j' * P := by
      simp only [mul_assoc]; rw [← mul_assoc P P, h.hP]
    have e4 : P * j * P * j' * P + P * j * E * j' * P = P := by
      rw [← add_mul, ← add_mul, ← mul_add, add_comm P E, h.hsum, mul_one, mul_assoc P j j', hjj, mul_one, h.hP]
    rw [this, show P * j * E * (j' * P) = P * j * E * j' * P by simp only [mul_assoc]]
    exact eq_sub_of_add_eq e4
  rw [add_mul, mul_add, mul_add, h.hE, e1, e2, e3, ← h.hsum]
  abel

section fact
variable {j Q : R} (hDQ : (E + P * j * P) * Q = 1) (hQD : Q * (E + P * j * P) = 1)
include hDQ hQD

lemma IsComplementaryIdempotents.idempotent_mul_comm : E * Q = Q * E := by
  have ED : E * (E + P * j * P) = E := by rw [mul_add, h.hE]; simp only [mul_assoc, h.EP', add_zero]
  have DE : (E + P * j * P) * E = E := by rw [add_mul, h.hE]; simp only [mul_assoc, h.hPE, mul_zero, add_zero]
  have h1 : Q * E = Q * E * Q := by
    calc Q * E = Q * E * ((E + P * j * P) * Q) := by rw [hDQ, mul_one]
      _ = Q * (E * (E + P * j * P)) * Q := by simp only [mul_assoc]
      _ = Q * E * Q := by rw [ED]
  have h2 : E * Q = Q * E * Q := by
    calc E * Q = (Q * (E + P * j * P)) * E * Q := by rw [hQD, one_mul]
      _ = Q * ((E + P * j * P) * E) * Q := by simp only [mul_assoc]
      _ = Q * E * Q := by rw [DE]
  rw [h2]; exact h1.symm

lemma IsComplementaryIdempotents.complementaryIdempotents_commute : P * Q = Q * P := h.comm_P (h.idempotent_mul_comm hDQ hQD).symm |>.symm

lemma IsComplementaryIdempotents.K1 : P * j * P * Q * P = P := by
  have DP : (E + P * j * P) * P = P * j * P := by
    rw [add_mul, h.hEP, zero_add]; simp only [mul_assoc, h.hP]
  calc P * j * P * Q * P = (E + P * j * P) * P * Q * P := by rw [DP]
    _ = (E + P * j * P) * (P * Q) * P := by simp only [mul_assoc]
    _ = (E + P * j * P) * Q * (P * P) := by rw [h.complementaryIdempotents_commute hDQ hQD] <;> simp only [mul_assoc]
    _ = P := by rw [hDQ, one_mul, h.hP]

lemma IsComplementaryIdempotents.K2 : P * Q * P * j * P = P := by
  have PD : P * (E + P * j * P) = P * j * P := by
    rw [mul_add, h.hPE, zero_add]; simp only [← mul_assoc, h.hP]
  calc P * Q * P * j * P = P * Q * (P * j * P) := by simp only [mul_assoc]
    _ = P * Q * (P * (E + P * j * P)) := by rw [PD]
    _ = P * (Q * P) * (E + P * j * P) := by simp only [mul_assoc]
    _ = P * P * (Q * (E + P * j * P)) := by rw [← h.complementaryIdempotents_commute hDQ hQD] <;> simp only [mul_assoc]
    _ = P := by rw [hQD, mul_one, h.hP]

theorem IsComplementaryIdempotents.fact :
    let X := E * j * (P * Q * P)
    let Y := P * Q * P * j * E
    X * X = 0 ∧ Y * Y = 0 ∧ P * X = 0 ∧ X * E = 0 ∧ E * Y = 0 ∧ Y * P = 0 ∧
      ((1 - X) * j * (1 - Y)) * E = E * ((1 - X) * j * (1 - Y)) := by
  intro X Y
  have hXX : X * X = 0 := by simp only [X, mul_assoc, h.PE', mul_zero]
  have hYY : Y * Y = 0 := by simp only [Y, mul_assoc, h.EP', mul_zero]
  have hPX : P * X = 0 := by simp only [X, mul_assoc, h.PE']
  have hXE : X * E = 0 := by simp only [X, mul_assoc, h.hPE, mul_zero]
  have hEY : E * Y = 0 := by simp only [Y, mul_assoc, h.EP']
  have hYP : Y * P = 0 := by simp only [Y, mul_assoc, h.hEP, mul_zero]
  refine ⟨hXX, hYY, hPX, hXE, hEY, hYP, ?_⟩
  have hEX : E * X = X := by simp only [X, ← mul_assoc, h.hE]
  have hYE : Y * E = Y := by simp only [Y, mul_assoc, h.hE]
  have hXjP : X * j * P = E * j * P := by
    calc X * j * P = E * j * (P * Q * P * j * P) := by simp only [X, mul_assoc]
      _ = E * j * P := by rw [h.K2 hDQ hQD]
  have hPjY : P * j * Y = P * j * E := by
    calc P * j * Y = (P * j * P * Q * P) * j * E := by simp only [Y, mul_assoc]
      _ = P * j * E := by rw [h.K1 hDQ hQD]
  set m := (1 - X) * j * (1 - Y) with hm
  have EmP : E * m * P = 0 := by
    calc E * m * P = E * (1 - X) * j * ((1 - Y) * P) := by simp only [hm, mul_assoc]
      _ = E * j * P - E * X * j * P := by rw [sub_mul, one_mul, hYP, sub_zero, mul_sub, mul_one, sub_mul, sub_mul]
      _ = 0 := by rw [hEX, hXjP, sub_self]
  have PmE : P * m * E = 0 := by
    calc P * m * E = P * (1 - X) * j * ((1 - Y) * E) := by simp only [hm, mul_assoc]
      _ = P * j * E - P * j * Y := by rw [mul_sub, mul_one, hPX, sub_zero, sub_mul, one_mul, hYE, mul_sub]
      _ = 0 := by rw [hPjY, sub_self]
  calc m * E = (E + P) * m * E := by rw [h.hsum, one_mul]
    _ = E * m * E + P * m * E := by rw [add_mul, add_mul]
    _ = E * m * E + E * m * P := by rw [PmE, EmP]
    _ = E * m * (E + P) := by rw [mul_add]
    _ = E * m := by rw [h.hsum, mul_one]

end fact

lemma IsComplementaryIdempotents.blk {n m : R} (hPn : P * n = P) (hnE : n * E = E) (hmE : m * E = E * m) :
    m = E * (n * m) * E + P * (n * m) * P := by
  have hmP := h.comm_P hmE
  have a1 : E * (n * m) * E = E * m := by
    rw [mul_assoc, mul_assoc, hmE, ← mul_assoc n E m, hnE, ← mul_assoc, h.hE]
  have a2 : P * (n * m) * P = P * m := by
    rw [← mul_assoc, hPn, mul_assoc, hmP, ← mul_assoc, h.hP]
  rw [a1, a2, ← add_mul, h.hsum, one_mul]

lemma IsComplementaryIdempotents.blk' {n m : R} (hPn : P * n = P) (hnE : n * E = E) (hmE : m * E = E * m) :
    m = E * (m * n) * E + P * (m * n) * P := by
  have hmP := h.comm_P hmE
  have a1 : E * (m * n) * E = E * m := by
    rw [mul_assoc E (m * n) E, mul_assoc m n E, hnE, hmE, ← mul_assoc, h.hE]
  have a2 : P * (m * n) * P = P * m := by
    rw [← mul_assoc P m n, ← hmP, mul_assoc m P n, hPn, mul_assoc, h.hP, hmP]
  rw [a1, a2, ← add_mul, h.hsum, one_mul]

end ring
end ArtinGaloisProofs.PositiveMonoidSymmetry
