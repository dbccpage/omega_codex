import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.Effectivity

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightCntA

open HR CcGEightB

theorem exists_prim (m : ℕ) (hm : 1 ≤ m) : ∃ z : Qb, IsPrimitiveRoot z m := by
  have : NeZero (m : Qb) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  have : NeZero m := ⟨by omega⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb m

theorem exists_multiset_nthRoots_power_sum (m : ℕ) (hm : 1 ≤ m) (a : Qbˣ) : ∃ B : Multiset Qbˣ, B.card = m ∧
    (∀ b ∈ B, (b : Qb) ^ m = a) ∧ ∀ k, (B.map fun b : Qbˣ => (b : Qb) ^ k).sum =
      if m ∣ k then (m : Qb) * (a : Qb) ^ (k / m) else 0 := by
  obtain ⟨z, hz⟩ := exists_prim m hm
  obtain ⟨b0, hb0⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qb) (by omega : 0 < m)
  have hb0n : b0 ≠ 0 := by
    intro h; subst h; rw [zero_pow (by omega)] at hb0; exact a.ne_zero hb0.symm
  have hzn : z ≠ 0 := hz.ne_zero (by omega)
  refine ⟨(Multiset.range m).map fun i => Units.mk0 (b0 * z ^ i) (mul_ne_zero hb0n (pow_ne_zero _ hzn)),
    by simp, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb
    simp only [Units.val_mk0]
    rw [mul_pow, hb0, ← pow_mul, mul_comm i m, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  · intro k
    rw [Multiset.map_map]
    have e1 : ∀ i, ((fun b : Qbˣ => (b : Qb) ^ k) ∘ fun i => Units.mk0 (b0 * z ^ i)
        (mul_ne_zero hb0n (pow_ne_zero _ hzn))) i = b0 ^ k * (z ^ k) ^ i := by
      intro i; simp only [Function.comp, Units.val_mk0]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i k, mul_comm]
    rw [Multiset.map_congr rfl (fun i _ => e1 i), Multiset.sum_map_mul_left, Multiset.range,
      Multiset.map_coe, Multiset.sum_coe, ← List.sum_toFinset _ List.nodup_range]
    rw [List.toFinset_range]
    change b0 ^ k * ∑ i ∈ Finset.range m, (z ^ k) ^ i = _
    split_ifs with hk
    · obtain ⟨j, rfl⟩ := hk
      have h1 : z ^ (m * j) = 1 := by rw [pow_mul, hz.pow_eq_one, one_pow]
      rw [h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Nat.mul_div_cancel_left j (by omega), pow_mul, hb0, mul_comm]
    · have hne : z ^ k ≠ 1 := fun h => hk ((hz.pow_eq_one_iff_dvd k).1 h)
      rw [geom_sum_eq hne, ← pow_mul, mul_comm k m, pow_mul, hz.pow_eq_one, one_pow, sub_self,
        zero_div, mul_zero]

theorem u_ofUnitsMultiset_non (PP : ValuationSubring Qb) (B : Multiset Qbˣ)
    (h : ∀ b ∈ B, PP.valuation (b : Qb) ≠ 1) : uMap PP (ofUnitsMultiset B) = 0 := by
  induction B using Multiset.induction_on with
  | empty => simp [ofUnitsMultiset, u_zero]
  | cons a B ih =>
    have e1 : ofUnitsMultiset (a ::ₘ B) = MonoidAlgebra.single a (1 : ℤ) + ofUnitsMultiset B := by simp [ofUnitsMultiset]
    rw [e1, u_add, u_single_nonunit PP a (h a (Multiset.mem_cons_self a B)),
      ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)), add_zero]

theorem u_single_unit (PP : ValuationSubring Qb) (a : Qbˣ) (h : PP.valuation (a : Qb) = 1) :
    uMap PP (MonoidAlgebra.single a (1 : ℤ)) = MonoidAlgebra.single (unitResidue₂ PP a h) (1 : ℤ) := by
  unfold uMap
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · simp only [h, dif_pos]
  · split_ifs <;> simp

theorem rk_u_ofUnitsMultiset_unit (PP : ValuationSubring Qb) (B : Multiset Qbˣ)
    (h : ∀ b ∈ B, PP.valuation (b : Qb) = 1) : rk (uMap PP (ofUnitsMultiset B)) = B.card := by
  induction B using Multiset.induction_on with
  | empty => simp [ofUnitsMultiset, u_zero, rk]
  | cons a B ih =>
    have e1 : ofUnitsMultiset (a ::ₘ B) = MonoidAlgebra.single a (1 : ℤ) + ofUnitsMultiset B := by simp [ofUnitsMultiset]
    rw [e1, u_add, rk_add, u_single_unit PP a (h a (Multiset.mem_cons_self a B)),
      CcGEightF.rk_single, ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)), Multiset.card_cons]
    push_cast; ring

end CcGEightCntA
end G
end PadicSections

end
