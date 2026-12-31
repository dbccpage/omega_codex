import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.TraceNorm

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanFixedCondZ

variable {F : Type} [Field F] [Fintype F]

lemma frobeniusOrbitNorm_pow_three (m : ℕ) (u : AlgebraicClosure F) : FrobeniusOrbitNorm F m u ^ 3 = FrobeniusOrbitNorm F m (u ^ 3) := by
  unfold FrobeniusOrbitNorm
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun i _ => pow_right_comm _ _ _)

lemma frobeniusOrbitNorm_pow_twentyOne_cube (hq : Fintype.card F = 64) (m : ℕ) (z : AlgebraicClosure F) :
    FrobeniusOrbitNorm F m (z ^ 21) ^ 3 = z ^ (Fintype.card F ^ m - 1) := by
  rw [frobeniusOrbitNorm_pow_three, ← pow_mul, ← FrobeniusTraceNormPow.frobeniusOrbitNorm_pow_card_sub_one, hq]

theorem z_iff (hq : Fintype.card F = 64) (m : ℕ) (hm : 1 ≤ m) (x : Fˣ) (z : AlgebraicClosure F)
    (hz : z ≠ 0) :
    algebraMap F _ ((x : F) ^ 3) * z ^ (Fintype.card F ^ m) = z ↔
      (z ^ 21) ^ (Fintype.card F ^ m) = z ^ 21 ∧
        FrobeniusOrbitNorm F m (z ^ 21) ^ 3 = algebraMap F _ ((x⁻¹ : Fˣ) : F) ^ 3 := by
  have hQ : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow _ _ Fintype.card_pos
  have hzQ : z ^ (Fintype.card F ^ m) = z * z ^ (Fintype.card F ^ m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hQ]
  have hx : (algebraMap F (AlgebraicClosure F) (x : F)) ≠ 0 := by simp
  have hx63 : (algebraMap F (AlgebraicClosure F) (x : F)) ^ 63 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (x : F) x.ne_zero
    rw [hq] at this
    rw [← map_pow, this, map_one]
  have hxi : algebraMap F (AlgebraicClosure F) ((x⁻¹ : Fˣ) : F) =
      (algebraMap F (AlgebraicClosure F) (x : F))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  rw [frobeniusOrbitNorm_pow_twentyOne_cube hq, hxi, map_pow]
  rw [show (z ^ 21) ^ (Fintype.card F ^ m) = (z ^ (Fintype.card F ^ m)) ^ 21 by
    rw [← pow_mul, ← pow_mul, mul_comm], hzQ]
  set c := z ^ (Fintype.card F ^ m - 1)
  set X := algebraMap F (AlgebraicClosure F) (x : F)
  constructor
  · intro h
    have hc : X ^ 3 * c = 1 := by
      apply mul_left_cancel₀ hz
      linear_combination h
    have hc' : c = (X⁻¹) ^ 3 := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hc
    refine ⟨?_, hc'⟩
    rw [mul_pow, hc', ← pow_mul, inv_pow, show 3 * 21 = 63 by norm_num, hx63, inv_one, mul_one]
  · rintro ⟨-, h⟩
    rw [h]
    field_simp

end KloostermanFixedCondZ
end G
end PadicSections
