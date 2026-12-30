import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.AlgebraicLowerBound

namespace PadicSections
namespace G

open Polynomial

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_pow_lt_valuation_of_isIntegral_inv (W : ValuationSubring A) {t : E} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap E A t) < 1)
    (hU : ∀ e : E, e ≠ 0 → ∃ k : ℤ, W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k)
    {x : A} (hx : x ≠ 0) (hi : IsIntegral E x⁻¹) :
    ∃ n : ℕ, W.valuation (algebraMap E A t) ^ n < W.valuation x := by
  obtain ⟨f, hm, hf⟩ := hi
  set T := W.valuation (algebraMap E A t) with hT
  obtain ⟨n, hn⟩ := exists_forall_valuation_mul_pow_lt_one W ht0 hvt hU f.coeff f.natDegree
  refine ⟨n, ?_⟩
  by_contra hno
  push Not at hno
  set Y := W.valuation x⁻¹ with hYd
  have hx0 : W.valuation x ≠ 0 := by simpa using hx
  have hTY : 1 ≤ T ^ n * Y := by
    rw [hYd, map_inv₀]
    calc (1 : W.ValueGroup) = W.valuation x * (W.valuation x)⁻¹ := (mul_inv_cancel₀ hx0).symm
      _ ≤ T ^ n * (W.valuation x)⁻¹ := mul_le_mul_of_nonneg_right hno zero_le
  have hTn : T ^ n ≤ 1 := pow_le_one₀ zero_le hvt.le
  have hY1 : 1 ≤ Y := by
    by_contra h
    push Not at h
    have : T ^ n * Y ≤ Y := mul_le_of_le_one_left zero_le hTn
    exact absurd (lt_of_le_of_lt (hTY.trans this) h) (lt_irrefl _)
  have hYpos : ∀ k : ℕ, 0 < Y ^ k := fun k => pow_pos (lt_of_lt_of_le zero_lt_one hY1) k
  simp only [eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  have hf2 := congrArg W.valuation hf
  rw [Valuation.map_neg, map_pow] at hf2
  revert hf2
  refine ne_of_lt (Valuation.map_sum_lt _ (hYpos _).ne' ?_)
  intro k hk
  rw [Finset.mem_range] at hk
  rw [map_mul, map_pow]
  by_contra h
  push Not at h
  have c1 : T ^ n * Y ^ f.natDegree < T ^ n * Y ^ f.natDegree :=
    calc T ^ n * Y ^ f.natDegree
        ≤ T ^ n * (W.valuation (algebraMap E A (f.coeff k)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left h zero_le
      _ = (W.valuation (algebraMap E A (f.coeff k)) * T ^ n) * Y ^ k := by ac_rfl
      _ < Y ^ k := mul_lt_of_lt_one_left (hYpos k) (hn k hk)
      _ ≤ (T ^ n * Y) * Y ^ k := le_mul_of_one_le_left zero_le hTY
      _ = T ^ n * Y ^ (k + 1) := by rw [pow_succ]; ac_rfl
      _ ≤ T ^ n * Y ^ f.natDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 (by omega)) zero_le
  exact lt_irrefl _ c1

end G
end PadicSections
