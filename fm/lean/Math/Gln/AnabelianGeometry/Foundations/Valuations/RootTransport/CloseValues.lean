import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.BivariateReadings
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.LocalPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.ConstantsRing

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem frobenius_periodic_pow {E : Type} [Field E] (p : ℕ) (a : E) (ha : ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a)
    (m : ℕ) : ∃ k, 1 ≤ k ∧ (a ^ m) ^ (p ^ k) = a ^ m := by
  obtain ⟨k, hk, h⟩ := ha
  exact ⟨k, hk, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem frobenius_periodic_inv {E : Type} [Field E] (p : ℕ) (a : E) (ha : ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a) :
    ∃ k, 1 ≤ k ∧ (a⁻¹) ^ (p ^ k) = a⁻¹ := by
  obtain ⟨k, hk, h⟩ := ha
  exact ⟨k, hk, by rw [inv_pow, h]⟩

theorem eq_zero_of_periodic_of_valuation_lt_one {E : Type} [Field E] (p : ℕ) [Fact p.Prime] (W : ValuationSubring E)
    (a : E) (ha : ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a) (hv : W.valuation a < 1) : a = 0 := by
  by_contra h0
  have h1 : a⁻¹ ∈ W := mem_valuationSubring_of_pow_char_pow_eq p W _ (frobenius_periodic_inv p a ha)
  have h2 := (W.valuation_le_one_iff _).2 h1
  rw [Valuation.map_inv] at h2
  have hne : W.valuation a ≠ 0 := by simpa using h0
  have : 1 ≤ W.valuation a := (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2
  exact absurd hv (not_lt.2 this)

theorem eq_of_periodic_of_valuation_sub_lt_one {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (W : ValuationSubring E) (a b : E) (ha : ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a)
    (hb : ∃ k, 1 ≤ k ∧ b ^ (p ^ k) = b) (hv : W.valuation (a - b) < 1) : a = b := by
  have hnb := (rc1KRing_holds p E b b hb hb).2.2
  have hs := (rc1KRing_holds p E a (-b) ha hnb).1
  rw [← sub_eq_add_neg] at hs
  exact sub_eq_zero.1 (eq_zero_of_periodic_of_valuation_lt_one p W _ hs hv)

theorem root_mem_valuationSubring_of_monic₂ {E : Type} [Field E] (W : ValuationSubring E) (F : E[X]) (hF : F.Monic)
    (hW : ∀ i, F.coeff i ∈ W) (α : E) (hα : F.eval α = 0) : α ∈ W := by
  by_contra hn
  have h1 : 1 < W.valuation α := not_le.1 fun h => hn ((W.valuation_le_one_iff α).1 h)
  set d := F.natDegree
  rw [eval_eq_sum_range, Finset.sum_range_succ] at hα
  have hd : F.coeff d = 1 := hF
  rw [hd, one_mul] at hα
  have he : α ^ d = -∑ i ∈ Finset.range d, F.coeff i * α ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hα
  have hne : W.valuation α ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h1))
  have hlt : W.valuation (∑ i ∈ Finset.range d, F.coeff i * α ^ i) < W.valuation α ^ d := by
    apply Valuation.map_sum_lt _ hne
    intro i hi
    rw [Valuation.map_mul, Valuation.map_pow]
    calc W.valuation (F.coeff i) * W.valuation α ^ i ≤ 1 * W.valuation α ^ i := by
          gcongr; exact (W.valuation_le_one_iff _).2 (hW i)
      _ = W.valuation α ^ i := one_mul _
      _ < W.valuation α ^ d := pow_lt_pow_right₀ h1 (Finset.mem_range.1 hi)
  have := congrArg W.valuation he
  rw [Valuation.map_neg, Valuation.map_pow] at this
  rw [← this] at hlt
  exact lt_irrefl _ hlt

theorem valuation_eval_sub_eval_lt_one₃ {E : Type} [Field E] (W : ValuationSubring E) (F P : E[X])
    (h : ∀ i, W.valuation (F.coeff i - P.coeff i) < 1) (α : E) (hα : α ∈ W) :
    W.valuation (F.eval α - P.eval α) < 1 := by
  rw [← eval_sub, eval_eq_sum_range]
  apply Valuation.map_sum_lt _ one_ne_zero
  intro i _
  rw [Valuation.map_mul, coeff_sub]
  calc W.valuation (F.coeff i - P.coeff i) * W.valuation (α ^ i)
        ≤ W.valuation (F.coeff i - P.coeff i) * 1 := by
          gcongr; exact (W.valuation_le_one_iff _).2 (W.pow_mem hα i)
    _ < 1 := by rw [mul_one]; exact h i

end G
end PadicSections

end
