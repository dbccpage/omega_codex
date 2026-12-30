import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.FactorThroughMultiplication

noncomputable section

namespace PadicSections
namespace G

theorem eq_one_of_pow_eq_one_linearOrderedWithZero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (n : ℕ) (hn : n ≠ 0)
    (h : a ^ n = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hn))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hn))

theorem rootOfUnity_eq_one_of_valuation_sub_one_lt_one₂ {K : Type} [Field K] (w : ValuationSubring K) (n : ℕ) (hn : n ≠ 0)
    (hvn : w.valuation (n : K) = 1) (η : K) (hη : η ^ n = 1) (hv : w.valuation (η - 1) < 1) :
    η = 1 := by
  have hη1 : w.valuation η = 1 := eq_one_of_pow_eq_one_linearOrderedWithZero _ n hn (by rw [← map_pow, hη, map_one])
  set S := ∑ i ∈ Finset.range n, η ^ i with hS
  have hprod : S * (η - 1) = 0 := by rw [hS, geom_sum_mul, hη, sub_self]
  have hk : ∀ k ∈ Finset.range n, w.valuation (η ^ k - 1) < 1 := by
    intro k _
    rw [← geom_sum_mul, map_mul]
    have h2 : w.valuation (∑ i ∈ Finset.range k, η ^ i) ≤ 1 := by
      apply Valuation.map_sum_le
      intro i _
      rw [map_pow, hη1, one_pow]
    calc w.valuation (∑ i ∈ Finset.range k, η ^ i) * w.valuation (η - 1)
        ≤ 1 * w.valuation (η - 1) := mul_le_mul_left h2 _
      _ < 1 := by rw [one_mul]; exact hv
  have hSn : w.valuation (S - n) < 1 := by
    have e : S - n = ∑ k ∈ Finset.range n, (η ^ k - 1) := by
      simp [hS, Finset.sum_sub_distrib]
    rw [e]
    exact Valuation.map_sum_lt _ one_ne_zero hk
  have hSv : w.valuation S = 1 := by
    have e : S = (S - n) + n := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hvn]; exact hSn), hvn]
  have hS0 : S ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hSv
    exact zero_ne_one hSv
  have := (mul_eq_zero.mp hprod).resolve_left hS0
  exact sub_eq_zero.mp this

theorem valuation_prime_natCast_eq_one {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p] (hl : l.Prime)
    (hlp : l ≠ p) (w : ValuationSubring K) : w.valuation (l : K) = 1 := by
  have h0 : (l : ZMod p) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff (ZMod p) p l] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hl).mp h).symm
  have h1 := ZMod.pow_card_sub_one_eq_one h0
  have h2 : (l : K) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) K) h1
    simpa using this
  exact eq_one_of_pow_eq_one_linearOrderedWithZero _ (p - 1) (by have := (Fact.out : p.Prime).two_le; omega)
    (by rw [← map_pow, h2, map_one])

theorem frobenius_map_rootOfUnity_eq_pow_of_valuation_sub_pow_lt_one {K : Type} [Field K] (w : ValuationSubring K) (n : ℕ) (hn : n ≠ 0)
    (hvn : w.valuation (n : K) = 1) (f : K →+* K) (Q : ℕ)
    (hf : ∀ a ∈ w, w.valuation (f a - a ^ Q) < 1) (t : K) (ht : t ^ n = 1) : f t = t ^ Q := by
  have ht1 : w.valuation t = 1 := eq_one_of_pow_eq_one_linearOrderedWithZero _ n hn (by rw [← map_pow, ht, map_one])
  have t0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht1
    exact zero_ne_one ht1
  have htw : t ∈ w := by
    rw [← ValuationSubring.valuation_le_one_iff, ht1]
  have hq0 : t ^ Q ≠ 0 := pow_ne_zero _ t0
  have key := rootOfUnity_eq_one_of_valuation_sub_one_lt_one₂ w n hn hvn (f t / t ^ Q) ?_ ?_
  · exact (div_eq_one_iff_eq hq0).mp key
  · rw [div_pow, ← map_pow, ht, map_one, ← pow_mul, mul_comm, pow_mul, ht, one_pow, div_one]
  · have e : f t / t ^ Q - 1 = (f t - t ^ Q) / t ^ Q := by field_simp
    rw [e, map_div₀, map_pow, ht1, one_pow, div_one]
    exact hf t htw

end G
end PadicSections
