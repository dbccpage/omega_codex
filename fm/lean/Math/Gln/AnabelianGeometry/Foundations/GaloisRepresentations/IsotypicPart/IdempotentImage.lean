import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Matrix

variable {E Γ : Type} [Field E] [Group Γ] {r : ℕ}

abbrev IdempotentRange (P : Matrix (Fin r) (Fin r) E) : Submodule E (Fin r → E) :=
  LinearMap.range (Matrix.toLin' P)

def IdempotentRangeCompression (P : Matrix (Fin r) (Fin r) E) (N : Matrix (Fin r) (Fin r) E) :
    Module.End E (IdempotentRange P) :=
  (Matrix.toLin' P).rangeRestrict ∘ₗ Matrix.toLin' N ∘ₗ (IdempotentRange P).subtype

theorem idempotentRangeCompression_apply (P N : Matrix (Fin r) (Fin r) E) (w : IdempotentRange P) :
    ((IdempotentRangeCompression P N w : IdempotentRange P) : Fin r → E) = P *ᵥ (N *ᵥ (w : Fin r → E)) := by
  simp [IdempotentRangeCompression, Matrix.toLin'_apply]

theorem idempotentRangeCompression_fix (P : Matrix (Fin r) (Fin r) E) (hP : P * P = P) (w : IdempotentRange P) :
    P *ᵥ (w : Fin r → E) = w := by
  obtain ⟨x, hx⟩ := w.2
  rw [← hx, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP]

theorem idempotentRangeCompression_one (P : Matrix (Fin r) (Fin r) E) (hP : P * P = P) :
    IdempotentRangeCompression P 1 = 1 := by
  ext w : 2
  rw [idempotentRangeCompression_apply, Matrix.one_mulVec, idempotentRangeCompression_fix P hP]; rfl

theorem idempotentRangeCompression_mul (P : Matrix (Fin r) (Fin r) E) (hP : P * P = P)
    (N N' : Matrix (Fin r) (Fin r) E) (hN : N * P = P * N) :
    IdempotentRangeCompression P (N * N') = IdempotentRangeCompression P N * IdempotentRangeCompression P N' := by
  ext w : 2
  rw [Module.End.mul_apply, idempotentRangeCompression_apply, idempotentRangeCompression_apply, idempotentRangeCompression_apply]
  simp only [Matrix.mulVec_mulVec]
  have e : P * (N * (P * N')) = P * (N * N') := by
    rw [← Matrix.mul_assoc N, hN, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hP]
  rw [e]

theorem idempotentRangeCompression_trace (P : Matrix (Fin r) (Fin r) E)
    (N : Matrix (Fin r) (Fin r) E) :
    LinearMap.trace E _ (IdempotentRangeCompression P N) = Matrix.trace (N * P) := by
  rw [IdempotentRangeCompression, LinearMap.trace_comp_comm']
  have : (IdempotentRange P).subtype ∘ₗ (Matrix.toLin' P).rangeRestrict = Matrix.toLin' P := by
    ext x; simp
  rw [LinearMap.comp_assoc, this, ← Matrix.toLin'_mul, LinearMap.trace_eq_matrix_trace E
    (Pi.basisFun E (Fin r)), LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

end G
end PadicSections
