import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.QuotientField
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.DicksonMonic

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {c d : F} {Y : Type} [Field Y]
  [Algebra (RatFuncClosure F) Y] {z y : Y} {σ : HE.GK (RatFunc F) →* RingAut Y}
  {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)} {io : Y ≃ₐ[RatFuncClosure F] Y}

theorem charP_two_of_algebra_ratFuncClosure (F : Type) [Field F] [CharP F 2] (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] :
    CharP Y 2 :=
  charP_of_injective_ringHom (f := (algebraMap (RatFuncClosure F) Y).comp (algebraMap F (RatFuncClosure F)))
    ((algebraMap (RatFuncClosure F) Y).injective.comp (algebraMap F (RatFuncClosure F)).injective) 2

theorem monic_quadratic_ne_zero {K : Type} [Field K] (u v : K) : (X ^ 2 + C u * X + C v : K[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : K[X] => p.coeff 2) h
  simp [coeff_X, coeff_C] at this

theorem X_sq_add_X_sub_C_ne_zero {K : Type} [Field K] (v : K) : (X ^ 2 + X - C v : K[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : K[X] => p.coeff 2) h
  simp [coeff_X, coeff_C] at this

theorem transcendental_add_involution (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    Transcendental (RatFuncClosure F) (z + io z) := by
  haveI : CharP Y 2 := charP_two_of_algebra_ratFuncClosure F Y
  intro halg
  have hK := hG.1.2.2
  obtain ⟨k0, hk0⟩ := hK _ halg
  have hz : IsAlgebraic (RatFuncClosure F) z := by
    refine ⟨X ^ 2 + C k0 * X + C (DicksonQuotientParam F c d), monic_quadratic_ne_zero _ _, ?_⟩
    simp only [map_add, map_mul, aeval_X_pow, aeval_X, aeval_C]
    rw [hk0, ← mul_involution_eq_dicksonQuotientParam hG]
    have : z ^ 2 + (z + io z) * z + z * io z = 2 * (z ^ 2 + z * io z) := by ring
    rw [this, CharTwo.two_eq_zero, zero_mul]
  obtain ⟨k1, hk1⟩ := hK _ hz
  have hy : IsAlgebraic (RatFuncClosure F) y := by
    refine ⟨X ^ 2 + X - C (k1 ^ 21 + (DicksonQuotientParam F c d / k1) ^ 21), X_sq_add_X_sub_C_ne_zero _, ?_⟩
    simp only [map_add, map_sub, aeval_X_pow, aeval_X, aeval_C, map_pow, map_div₀]
    rw [hk1, hG.2.2.2.1]
    show z ^ 21 + (algebraMap (RatFuncClosure F) Y (DicksonQuotientParam F c d) / z) ^ 21 - _ = 0
    rw [sub_self]
  obtain ⟨k2, hk2⟩ := hK _ hy
  obtain ⟨x, hx, -⟩ := hG.1.2.1
  have hle : IntermediateField.adjoin (RatFuncClosure F) ({z, y} : Set Y) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro u (rfl | hu)
    · exact IntermediateField.mem_bot.2 ⟨k1, hk1⟩
    · rw [Set.mem_singleton_iff] at hu; subst hu
      exact IntermediateField.mem_bot.2 ⟨k2, hk2⟩
  obtain ⟨k3, hk3⟩ := IntermediateField.mem_bot.1 (hle (hG.2.2.2.2.1 x))
  exact hx (hk3 ▸ isAlgebraic_algebraMap k3)

end G
end PadicSections
