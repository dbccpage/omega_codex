import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ValuationOverRationalPrime

variable {K : Type*} [Field K] (PP : ValuationSubring K)

theorem nat_le (n : ℕ) : PP.valuation (n : K) ≤ 1 :=
  (PP.valuation_le_one_iff _).2 (natCast_mem PP n)

theorem int_le (n : ℤ) : PP.valuation (n : K) ≤ 1 :=
  (PP.valuation_le_one_iff _).2 (intCast_mem PP n)

theorem prime_ne (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (hv : PP.valuation (p : K) < 1) : PP.valuation (q : K) = 1 := by
  by_contra h
  have hlt : PP.valuation (q : K) < 1 := lt_of_le_of_ne (nat_le PP q) h
  have hc : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hqp.symm)
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (a : K) * (p : K) + (b : K) * (q : K) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) hab
  have h2 : PP.valuation ((a : K) * (p : K) + (b : K) * (q : K)) < 1 := by
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (int_le PP a)) hv
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (int_le PP b)) hlt
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem nat_eq (p : ℕ) (hp : p.Prime) (hv : PP.valuation (p : K) < 1) (n : ℕ) (hn : n ≠ 0) :
    PP.valuation (n : K) = PP.valuation (p : K) ^ (n.factorization p) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simp
  | prime q hq =>
    by_cases hqp : q = p
    · subst hqp; rw [hq.factorization_self, pow_one]
    · rw [prime_ne PP p q hp hq hqp hv, Nat.factorization_eq_zero_of_not_dvd, pow_zero]
      intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd).symm
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := fun h => hn (by rw [h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hn (by rw [h, mul_zero])
    rw [Nat.cast_mul, map_mul, ha ha0, hb hb0, Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
      pow_add]

theorem root_mem (P : Polynomial ℤ) (hP : P.Monic) (α : K)
    (hα : α ∈ (P.map (Int.castRingHom K)).roots) : α ∈ PP := by
  have h0 := (Polynomial.mem_roots'.1 hα).2
  have hI : IsIntegral ℤ α := by
    refine ⟨P, hP, ?_⟩
    rw [algebraMap_int_eq, ← Polynomial.eval_map]
    exact h0
  have hI2 : IsIntegral PP α := hI.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := PP) (K := K)).1 hI2
  rw [← hy]
  exact y.2

theorem pow_le_one (u : K) (hu : PP.valuation u ≤ 1) (k : ℕ) : PP.valuation (u ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ zero_le hu

theorem sum_pow_le (u : K) (hu : PP.valuation u ≤ 1) (n : ℕ) :
    PP.valuation (∑ k ∈ Finset.range n, u ^ k) ≤ 1 :=
  Valuation.map_sum_le _ fun k _ => pow_le_one PP u hu k

theorem near_one_le (p : ℕ) (hv : PP.valuation (p : K) < 1) (u : K)
    (hu : PP.valuation (u - 1) < PP.valuation (p : K)) : PP.valuation u ≤ 1 := by
  have e : u = 1 + (u - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hu.trans hv), map_one]

theorem pow_near (p : ℕ) (hv : PP.valuation (p : K) < 1) (u : K)
    (hu : PP.valuation (u - 1) < PP.valuation (p : K)) (k : ℕ) :
    PP.valuation (u ^ k - 1) < PP.valuation (p : K) := by
  rw [← mul_geom_sum, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (sum_pow_le PP u (near_one_le PP p hv u hu) k)) hu

theorem pow_p_eq (p : ℕ) (hv : PP.valuation (p : K) < 1) (u : K)
    (hu : PP.valuation (u - 1) < PP.valuation (p : K)) :
    PP.valuation (u ^ p - 1) = PP.valuation (p : K) * PP.valuation (u - 1) := by
  have hu1 := near_one_le PP p hv u hu
  have hs : ∑ i ∈ Finset.range p, u ^ i = (p : K) + ∑ i ∈ Finset.range p, (u ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have hr : PP.valuation (∑ i ∈ Finset.range p, (u ^ i - 1)) < PP.valuation (p : K) :=
    Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le hu)) fun i _ => pow_near PP p hv u hu i
  rw [← mul_geom_sum, map_mul, hs, Valuation.map_add_eq_of_lt_left _ hr, mul_comm]

theorem one_sub_nonunit (α : K) (h : PP.valuation α < 1) (m : ℕ) (hm : m ≠ 0) :
    PP.valuation (1 - α ^ m) = 1 := by
  apply Valuation.map_one_sub_of_lt
  rw [map_pow]; exact pow_lt_one₀ zero_le h hm

end ValuationOverRationalPrime
end G
end PadicSections
