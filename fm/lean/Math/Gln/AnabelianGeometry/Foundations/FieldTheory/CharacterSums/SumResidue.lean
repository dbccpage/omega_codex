import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.TraceNonzero
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.TeichmullerCharacter

namespace PadicSections
namespace G

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Fintype F] [CharP F p]

omit [Fintype F] in
theorem pow_mul_inv_eq_pow_sub_one (x : F) {m : ℕ} (hm : 2 ≤ m) : x ^ m * x⁻¹ = x ^ (m - 1) := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega), zero_pow (by omega), zero_mul]
  · rw [pow_sub₀ x hx (by omega : 1 ≤ m), pow_one]

omit [CharP F p] in
theorem sum_mul_inv_eq_neg_one : ∑ x : F, x * x⁻¹ = -1 := by
  classical
  have : ∀ x : F, x * x⁻¹ = if x ≠ 0 then 1 else 0 := fun x => by
    by_cases h : x = 0 <;> simp [h]
  simp_rw [this]
  rw [Finset.sum_boole, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero]
  simp

theorem sum_sq_add_self_add_pow_mul_inv (hq : Fintype.card F = p ^ 2) (hp2 : p ≠ 2) :
    ∑ x : F, ((x ^ 2 + x) + (x ^ 2 + x) ^ p) * x⁻¹ = -1 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have e : ∀ x : F, ((x ^ 2 + x) + (x ^ 2 + x) ^ p) * x⁻¹ =
      x ^ (2 - 1) + x * x⁻¹ + (x ^ (2 * p - 1) + x ^ (p - 1)) := fun x => by
    rw [add_pow_char, ← pow_mul, add_mul, add_mul, add_mul, pow_mul_inv_eq_pow_sub_one x (le_refl 2),
      pow_mul_inv_eq_pow_sub_one x (by omega : 2 ≤ 2 * p), pow_mul_inv_eq_pow_sub_one x (by omega : 2 ≤ p)]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mul_inv_eq_neg_one]
  have h9 : 2 * p + 1 < p ^ 2 := by nlinarith
  rw [FiniteField.sum_pow_lt_card_sub_one F (2 - 1) (by omega),
    FiniteField.sum_pow_lt_card_sub_one F (2 * p - 1) (by rw [hq]; omega),
    FiniteField.sum_pow_lt_card_sub_one F (p - 1) (by rw [hq]; omega)]
  ring

theorem sum_neg_two_mul_add_pow_mul_inv (hq : Fintype.card F = p ^ 2) (hp2 : p ≠ 2) :
    ∑ x : F, ((-2 * x) + (-2 * x) ^ p) * x⁻¹ = 2 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have e : ∀ x : F, ((-2 * x) + (-2 * x) ^ p) * x⁻¹ =
      -2 * (x * x⁻¹) + (-2) ^ p * x ^ (p - 1) := fun x => by
    rw [mul_pow, add_mul, mul_assoc, mul_assoc, pow_mul_inv_eq_pow_sub_one x (by omega : 2 ≤ p)]
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mul_inv_eq_neg_one]
  have h9 : 2 * p + 1 < p ^ 2 := by nlinarith
  rw [FiniteField.sum_pow_lt_card_sub_one F (p - 1) (by rw [hq]; omega)]
  ring

variable [Algebra (ZMod p) F] (PP : ValuationSubring (AlgebraicClosure ℚ))
  [Algebra (ZMod p) (IsLocalRing.ResidueField PP)]
  (τ : F →ₐ[ZMod p] IsLocalRing.ResidueField PP)

omit [CharP F p] in
theorem residue_sum_trace_mul_invTeichmullerCharacter (hq : Fintype.card F = p ^ 2) (w : F → F) :
    IsLocalRing.residue PP (∑ x, ((Algebra.trace (ZMod p) F (w x)).val : PP) *
      InvTeichmullerCharacter PP τ.toRingHom x) = τ (∑ x, (w x + w x ^ p) * x⁻¹) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, map_natCast, residue_invTeichmullerCharacter, map_mul, map_inv₀, ← algebraMap_trace_eq_add_pow hq,
    AlgHom.commutes]
  congr 1
  conv_rhs => rw [← ZMod.natCast_zmod_val (Algebra.trace (ZMod p) F (w x))]
  rw [map_natCast]

end G
end PadicSections
