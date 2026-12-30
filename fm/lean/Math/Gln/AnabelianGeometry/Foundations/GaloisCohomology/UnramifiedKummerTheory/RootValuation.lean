import Mathlib

namespace PadicSections
namespace G

theorem rootOfUnity_eq_one_of_valuation_sub_lt {A : Type} [Field A] (W : ValuationSubring A) {ξ : A} {m : ℕ}
    (hm : m ≠ 0) (hξm : ξ ^ m = 1) (hv : W.valuation (m : A) = 1)
    (hlt : W.valuation (ξ - 1) < 1) : ξ = 1 := by
  by_contra hξ1
  have hξW : ξ ∈ W := by
    rw [← ValuationSubring.valuation_le_one_iff]
    by_contra h
    push Not at h
    have : 1 < W.valuation ξ ^ m := one_lt_pow₀ h hm
    rw [← map_pow, hξm, map_one] at this
    exact lt_irrefl _ this
  have hsum : (∑ i ∈ Finset.range m, ξ ^ i) = 0 := by
    have := geom_sum_mul ξ m
    rw [hξm, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hξ1)
  set c : A := -∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, ξ ^ j with hc
  have hmc : (m : A) = (ξ - 1) * c := by
    have : (ξ - 1) * c = ∑ i ∈ Finset.range m, (1 - ξ ^ i) := by
      rw [hc, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, geom_sum_mul]; ring
    rw [this, Finset.sum_sub_distrib, hsum]; simp
  have hcW : c ∈ W := by
    rw [hc]
    exact W.neg_mem _ (W.sum_mem fun i _ => W.sum_mem fun j _ => W.pow_mem hξW _)
  have hcv : W.valuation c ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hcW
  have : W.valuation (m : A) < 1 := by
    rw [hmc, map_mul]
    calc W.valuation (ξ - 1) * W.valuation c ≤ W.valuation (ξ - 1) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  rw [hv] at this
  exact lt_irrefl _ this


theorem exists_valuation_eq_pow_of_root_fixed {E A : Type} [Field E] [Field A] [Algebra E A] (W : ValuationSubring A)
    (τ : A ≃ₐ[E] A) (hτ : ∀ a ∈ W, W.valuation (τ a - a) < 1) {M : ℕ} (hM0 : M ≠ 0)
    (hM : W.valuation (M : A) = 1) {t : E} (ht : t ≠ 0) {s ζ : A}
    (hs : s ^ M = algebraMap E A t) (hζ : IsPrimitiveRoot ζ M) (hτs : τ s = ζ * s)
    (hgen : ∀ e : E, e ≠ 0 → ∃ k : ℤ,
      W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k)
    {b : E} (hb : b ≠ 0) {β : A} (hβ : β ^ M = algebraMap E A b) (hτβ : τ β = β) :
    ∃ x : E, x ≠ 0 ∧ W.valuation (algebraMap E A b) = W.valuation (algebraMap E A x) ^ M := by
  obtain ⟨k, hk⟩ := hgen b hb
  have hti : algebraMap E A t ≠ 0 := (map_ne_zero _).mpr ht
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hM0] at hs
    exact hti hs.symm
  have hbi : algebraMap E A b ≠ 0 := (map_ne_zero _).mpr hb
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hM0] at hβ
    exact hbi hβ.symm
  set y : A := β * s ^ (-k) with hy
  have hy0 : y ≠ 0 := mul_ne_zero hβ0 (zpow_ne_zero _ hs0)
  have hyM : y ^ M = algebraMap E A b * (algebraMap E A t) ^ (-k) := by
    rw [hy, mul_pow, hβ, ← hs, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (-k : ℤ) (M : ℤ)]
  have hvy : W.valuation y = 1 := by
    have h1 : W.valuation y ^ M = 1 := by
      rw [← map_pow, hyM, map_mul, map_zpow₀, hk, ← zpow_add₀, add_neg_cancel, zpow_zero]
      intro h0
      exact hti ((Valuation.zero_iff _).mp h0)
    rcases lt_trichotomy (W.valuation y) 1 with h | h | h
    · exact absurd h1 (ne_of_lt (pow_lt_one₀ zero_le h hM0))
    · exact h
    · exact absurd h1 (ne_of_gt (one_lt_pow₀ h hM0))
  have hτy : τ y = ζ ^ (-k) * y := by
    rw [hy, map_mul, map_zpow₀, hτβ, hτs, mul_zpow]; ring
  have hyW : y ∈ W := (ValuationSubring.valuation_le_one_iff _ _).mp hvy.le
  have hlt : W.valuation (ζ ^ (-k) - 1) < 1 := by
    have := hτ y hyW
    rwa [hτy, show ζ ^ (-k) * y - y = (ζ ^ (-k) - 1) * y by ring, map_mul, hvy, mul_one] at this
  have hξM : (ζ ^ (-k)) ^ M = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have h1 := rootOfUnity_eq_one_of_valuation_sub_lt W hM0 hξM hM hlt
  obtain ⟨j, hj⟩ := (hζ.zpow_eq_one_iff_dvd (-k)).mp h1
  refine ⟨t ^ (-j), zpow_ne_zero _ ht, ?_⟩
  rw [hk, map_zpow₀, map_zpow₀, ← zpow_natCast, ← zpow_mul]
  congr 1
  linear_combination -hj

end G
end PadicSections
