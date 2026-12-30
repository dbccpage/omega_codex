import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.GaussCriterion

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdOneK1Val_holds : ConstantReductionValueOfConstant := by
  intro k₁ E _ _ _ hac O W z y hWc hzW hzc hy0 Q hQ hQy
  have hG := (grdNineDGauss_holds k₁ E hac O W z hWc hzW hzc).2
  have pval : ∀ P : k₁[X], P ≠ 0 → ∃ a : k₁, a ≠ 0 ∧
      W.valuation (aeval z P) = W.valuation (algebraMap k₁ E a) := by
    intro P hP
    obtain ⟨i₀, hi₀, hmax⟩ := P.support.exists_max_image (fun i => O.valuation (P.coeff i))
      (Polynomial.support_nonempty.2 hP)
    set a := P.coeff i₀ with hadef
    have ha : a ≠ 0 := Polynomial.mem_support_iff.1 hi₀
    have hva : O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
    refine ⟨a, ha, ?_⟩
    have hP' := hG (C a⁻¹ * P) (fun i => ?_) ⟨i₀, ?_⟩
    · have e : aeval z P = algebraMap k₁ E a * aeval z (C a⁻¹ * P) := by
        rw [map_mul, aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
      rw [e, map_mul, hP', mul_one]
    · rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
      by_cases hi : i ∈ P.support
      · have := hmax i hi
        rw [inv_mul_le_iff₀ (zero_lt_iff.2 hva), mul_one]
        exact this
      · have h0 : P.coeff i = 0 := by simpa using hi
        rw [h0, map_zero, mul_zero]
        exact zero_le
    · rw [coeff_C_mul, ← hadef, inv_mul_cancel₀ ha, map_one]
  set t : ℕ → E := fun i => aeval z (Q.coeff i) * y ^ i with htdef
  have hsum : ∑ i ∈ Q.support, t i = 0 := by
    rw [eval₂_eq_sum] at hQy
    simpa [Polynomial.sum, t] using hQy
  have hvy0 : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have ht : ∀ i ∈ Q.support, ∃ a, a ≠ 0 ∧
      W.valuation (t i) = W.valuation (algebraMap k₁ E a) * W.valuation y ^ i := by
    intro i hi
    obtain ⟨a, ha, hv⟩ := pval _ (mem_support_iff.1 hi)
    exact ⟨a, ha, by rw [htdef, map_mul, map_pow, hv]⟩
  have ht0 : ∀ i ∈ Q.support, W.valuation (t i) ≠ 0 := by
    intro i hi
    obtain ⟨a, ha, hv⟩ := ht i hi
    rw [hv]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha))
      (pow_ne_zero _ hvy0)
  obtain ⟨i₁, hi₁, hmax⟩ := Q.support.exists_max_image (fun i => W.valuation (t i))
    (support_nonempty.2 hQ)
  have htwo : ∃ j ∈ Q.support, j ≠ i₁ ∧ W.valuation (t j) = W.valuation (t i₁) := by
    by_contra hn
    push Not at hn
    have := Valuation.map_sum_eq_of_lt W.valuation hi₁ (fun j hj => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
      exact lt_of_le_of_ne (hmax j hj.1) (hn j hj.1 hj.2))
    rw [hsum, map_zero] at this
    exact ht0 i₁ hi₁ this.symm
  obtain ⟨j, hj, hji, hjv⟩ := htwo
  obtain ⟨a, ha, hva⟩ := ht i₁ hi₁
  obtain ⟨b, hb, hvb⟩ := ht j hj
  rw [hva, hvb] at hjv
  have key : ∀ (i j : ℕ) (a b : k₁), i < j → b ≠ 0 →
      W.valuation (algebraMap k₁ E a) * W.valuation y ^ i =
        W.valuation (algebraMap k₁ E b) * W.valuation y ^ j →
      ∃ c : k₁, W.valuation y = W.valuation (algebraMap k₁ E c) := by
    intro i j a b hij hb h
    obtain ⟨n, rfl⟩ : ∃ n, j = i + (n + 1) := ⟨j - i - 1, by omega⟩
    have h2 : W.valuation (algebraMap k₁ E a) =
        W.valuation (algebraMap k₁ E b) * W.valuation y ^ (n + 1) := by
      apply mul_right_cancel₀ (pow_ne_zero i hvy0)
      rw [h, pow_add, mul_comm (W.valuation y ^ i), mul_assoc]
    have hbv : W.valuation (algebraMap k₁ E b) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hb)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.succ_pos n)
    refine ⟨c, (pow_left_inj₀ zero_le zero_le (Nat.succ_ne_zero n)).1 ?_⟩
    conv_rhs => rw [← map_pow, ← map_pow, hc, map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hbv]
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i₁ b a h ha hjv
  · exact key i₁ j a b h hb hjv.symm

end G
end PadicSections
