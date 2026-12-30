import Mathlib

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector

structure pjO {A : Type} [Ring A] (a b c : A) : Prop where
  one : a + b + c = 1
  aa : a * a = a
  ab : a * b = 0
  ac : a * c = 0
  ba : b * a = 0
  bb : b * b = b
  bc : b * c = 0
  ca : c * a = 0
  cb : c * b = 0
  cc : c * c = c

variable {A : Type} [Ring A] {a b c : A}

theorem pjO.map {B : Type} [Ring B] (φ : A →+* B) (h : pjO a b c) : pjO (φ a) (φ b) (φ c) := by
  refine ⟨by rw [← map_add, ← map_add, h.one, map_one], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← map_mul] <;>
    simp only [h.aa, h.ab, h.ac, h.ba, h.bb, h.bc, h.ca, h.cb, h.cc, map_zero]

theorem pjO.l (h : pjO a b c) (X : A) : (a * (a * X) = a * X ∧ a * (b * X) = 0 ∧ a * (c * X) = 0) ∧
    (b * (a * X) = 0 ∧ b * (b * X) = b * X ∧ b * (c * X) = 0) ∧
    (c * (a * X) = 0 ∧ c * (b * X) = 0 ∧ c * (c * X) = c * X) := by
  simp only [← mul_assoc, h.aa, h.ab, h.ac, h.ba, h.bb, h.bc, h.ca, h.cb, h.cc, zero_mul, and_self]

theorem pjO.dec (h : pjO a b c) (X : A) : X = a * X + b * X + c * X := by
  rw [← add_mul, ← add_mul, h.one, one_mul]

def idempotentDiagonalPart (a b c P : A) : A := a * (P * a) + b * (P * b) + c * (P * c)
def pjM (a b c P : A) : A := a * (P * b) + a * (P * c) + b * (P * c)
def conjugationNilpotentPart (a b c P : A) : A := (1 - 2 * (idempotentDiagonalPart a b c P + pjM a b c P)) * pjM a b c P

theorem conjugationNilpotentPart_strictly_triangular (h : pjO a b c) (P : A) :
    conjugationNilpotentPart a b c P * a = 0 ∧ c * conjugationNilpotentPart a b c P = 0 ∧ b * (conjugationNilpotentPart a b c P * b) = 0 := by
  have l := h.l
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [conjugationNilpotentPart, idempotentDiagonalPart, pjM, two_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, l, h.aa, h.ab,
      h.ac, h.ba, h.bb, h.bc, h.ca, h.cb, h.cc, mul_zero, add_zero, zero_add, sub_zero, zero_mul, sub_self]

theorem one_add_conjugationNilpotentPart_mul_diagonal (h : pjO a b c) {P : A} (hP : P * P = P) (h1 : b * (P * a) = 0) (h2 : c * (P * a) = 0)
    (h3 : c * (P * b) = 0) : (1 + conjugationNilpotentPart a b c P) * idempotentDiagonalPart a b c P = P * (1 + conjugationNilpotentPart a b c P) := by
  have l := h.l
  have e : idempotentDiagonalPart a b c P + pjM a b c P = P := by
    have : P = (a + b + c) * P * (a + b + c) := by rw [h.one, one_mul, mul_one]
    conv_rhs => rw [this]
    simp only [idempotentDiagonalPart, pjM, mul_add, add_mul, mul_assoc, h1, h2, h3]
    abel
  have hP' : ∀ X, P * (P * X) = P * X := fun X => by rw [← mul_assoc, hP]
  have q : ∀ X, P * X = P * (a * X) + P * (b * X) + P * (c * X) := fun X => by
    rw [← mul_add, ← mul_add, ← h.dec]
  have h1' : ∀ X, b * (P * (a * X)) = 0 := fun X => by rw [← mul_assoc P, ← mul_assoc b, h1, zero_mul]
  have h2' : ∀ X, c * (P * (a * X)) = 0 := fun X => by rw [← mul_assoc P, ← mul_assoc c, h2, zero_mul]
  have h3' : ∀ X, c * (P * (b * X)) = 0 := fun X => by rw [← mul_assoc P, ← mul_assoc c, h3, zero_mul]
  have d1 : a * (P * (a * (P * a))) = a * (P * a) := by
    have := q (P * a); rw [h1, h2, hP', mul_zero, add_zero, add_zero] at this; rw [← this]
  have d2 : b * (P * (b * (P * b))) = b * (P * b) := by
    have := congrArg (b * ·) (q (P * b))
    simp only [hP', h3, mul_add, h1', mul_zero, add_zero, zero_add] at this; exact this.symm
  have d3 : c * (P * (c * (P * c))) = c * (P * c) := by
    have := congrArg (c * ·) (q (P * c))
    simp only [hP', mul_add, h2', h3', zero_add] at this; exact this.symm
  have hD : idempotentDiagonalPart a b c P * idempotentDiagonalPart a b c P = idempotentDiagonalPart a b c P := by
    simp only [idempotentDiagonalPart, mul_add, add_mul, mul_assoc, l, d1, d2, d3, mul_zero, add_zero, zero_add]
  have hM : pjM a b c P = P - idempotentDiagonalPart a b c P := eq_sub_of_add_eq' e
  rw [conjugationNilpotentPart, e, hM]
  generalize idempotentDiagonalPart a b c P = D at hD ⊢
  have hD' : ∀ X, D * (D * X) = D * X := fun X => by rw [← mul_assoc, hD]
  simp only [two_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, hP, hP', hD]
  abel

theorem one_add_mul_one_sub_add_sq_eq_one (h : pjO a b c) {n : A} (h1 : n * a = 0) (h2 : c * n = 0) (h3 : b * (n * b) = 0) :
    (1 + n) * (1 - n + n * n) = 1 ∧ (1 - n + n * n) * (1 + n) = 1 := by
  have e : ∀ X, n * (n * X) = n * (b * (n * X)) := fun X => by
    conv_lhs => rw [h.dec (n * X), ← mul_assoc c, h2, zero_mul, add_zero, mul_add, ← mul_assoc n a, h1, zero_mul,
      zero_add]
  have e3 : n * (n * n) = 0 := by
    have e1 := e 1
    rw [mul_one] at e1
    rw [e, e1, ← mul_assoc n b n, ← mul_assoc b, h3, zero_mul, mul_zero]
  constructor <;> simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, e3] <;> abel

end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
