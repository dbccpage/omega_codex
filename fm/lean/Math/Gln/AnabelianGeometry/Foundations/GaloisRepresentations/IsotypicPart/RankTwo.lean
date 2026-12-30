import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Matrix

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem idempotentCompression_pow₂ {E Γ : Type} [Field E] [Group Γ] {r : ℕ}
    (R : Γ →* Matrix (Fin r) (Fin r) E) (P : Matrix (Fin r) (Fin r) E) (hP : P * P = P)
    (hc : ∀ g, R g * P = P * R g) (g : Γ) (m : ℕ) :
    IdempotentRangeCompression P (R g) ^ m = IdempotentRangeCompression P (R (g ^ m)) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, map_one, idempotentRangeCompression_one P hP]
  | succ m ih => rw [pow_succ, ih, ← idempotentRangeCompression_mul P hP _ _ (hc _), ← map_mul, ← pow_succ]

theorem isUnit_idempotentCompression₂ {E Γ : Type} [Field E] [Group Γ] {r : ℕ}
    (R : Γ →* Matrix (Fin r) (Fin r) E) (P : Matrix (Fin r) (Fin r) E) (hP : P * P = P)
    (hc : ∀ g, R g * P = P * R g) (g : Γ) : IsUnit (IdempotentRangeCompression P (R g)) :=
  ⟨⟨IdempotentRangeCompression P (R g), IdempotentRangeCompression P (R g⁻¹),
    by rw [← idempotentRangeCompression_mul P hP _ _ (hc _), ← map_mul, mul_inv_cancel, map_one,
      idempotentRangeCompression_one P hP],
    by rw [← idempotentRangeCompression_mul P hP _ _ (hc _), ← map_mul, inv_mul_cancel, map_one,
      idempotentRangeCompression_one P hP]⟩, rfl⟩

theorem finrank_idempotentRange_eq_two₂ {E L Γ : Type} [Field E] [CharZero E] [Field L] [Group Γ] {r : ℕ}
    (f : E →+* L) (R : Γ →* Matrix (Fin r) (Fin r) E) (P : Matrix (Fin r) (Fin r) E)
    (hP : P * P = P) (hc : ∀ g, R g * P = P * R g) (g : Γ) (u v : L) (huv : u * v ≠ 0)
    (h : ∀ m : ℕ, 1 ≤ m → f (Matrix.trace (R g ^ m * P)) = u ^ m + v ^ m) :
    Module.finrank E (IdempotentRange P) = 2 := by
  refine finrank_eq_two_of_trace_pow_eq_power_sum f (IdempotentRangeCompression P (R g)) (isUnit_idempotentCompression₂ R P hP hc g) u v huv ?_
  intro m hm
  rw [idempotentCompression_pow₂ R P hP hc, idempotentRangeCompression_trace, map_pow, h m hm]

end G
end PadicSections
