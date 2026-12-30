import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityPowerSums

open Finset

variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

theorem prod_one_add_mul_eq_sum_esymm_mul_pow {r : ℕ} (n : ℕ) (a : Fin r → K) (y : K) (h : r ≤ n) :
    ∏ i, (1 + a i * y) = ∑ k ∈ range (n + 1), es a k * y ^ k := by
  classical
  rw [Finset.prod_one_add]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun t _ => by
      rw [mem_range]
      have := Finset.card_le_univ t
      simp only [Fintype.card_fin] at this
      omega)]
  refine sum_congr rfl fun k _ => ?_
  rw [es, Finset.esymm_map_val, Finset.powersetCard_eq_filter, Finset.sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (mem_filter.1 ht).2]

theorem valuation_natCast_nonneg (n : ℕ) : 0 ≤ v (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact AddValuation.map_le_add v ih (by rw [AddValuation.map_one])

theorem valuation_prod_nonpos {ι : Type} (t : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ t, v (f i) ≤ 0) : v (∏ i ∈ t, f i) ≤ 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [AddValuation.map_one]
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, AddValuation.map_mul]
    exact add_nonpos (hf j (mem_insert_self j t))
      (ih fun i hi => hf i (mem_insert_of_mem hi))


theorem newton_bound_valuation_holds : FinalLeaf v := by
  intro r s r' a b C m κ hr hs hm hCm hex hb hk hfin
  obtain ⟨j0, hj0⟩ := hex
  have hx0 : a j0 ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hj0
    exact WithTop.top_ne_coe hj0
  set y : K := -(a j0)⁻¹ with hy
  have hvy : v y = (((-m : ℚ)) : WithTop ℚ) := by
    rw [hy, AddValuation.map_neg, AddValuation.map_inv, hj0]
    rfl
  have hP0 : ∏ i, (1 + a i * y) = 0 :=
    Finset.prod_eq_zero (mem_univ j0) (by rw [hy, mul_neg, mul_inv_cancel₀ hx0]; ring)
  have hP := prod_one_add_mul_eq_sum_esymm_mul_pow r' a y hr
  have hQ := prod_one_add_mul_eq_sum_esymm_mul_pow r' b y hs
  set D : K := ∑ k ∈ range (r' + 1),
    ((r'.factorial : ℕ) : K) * (es a k - es b k) * y ^ k with hD
  have hDQ : D = -(((r'.factorial : ℕ) : K) * ∏ i, (1 + b i * y)) := by
    have : D = ((r'.factorial : ℕ) : K) *
        (∑ k ∈ range (r' + 1), es a k * y ^ k - ∑ k ∈ range (r' + 1), es b k * y ^ k) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [this, ← hP, ← hQ, hP0]
    ring
  have hlow : (((κ - (r' : ℚ) * m : ℚ)) : WithTop ℚ) ≤ v D := by
    refine AddValuation.map_le_sum v fun k hk' => ?_
    have hkr : k ≤ r' := by rw [mem_range] at hk'; omega
    obtain ⟨A, hA⟩ := Nat.factorial_dvd_factorial hkr
    have hc : ((r'.factorial : ℕ) : K) = ((k.factorial : ℕ) : K) * (A : K) := by
      rw [hA, Nat.cast_mul]
    have ht : ((r'.factorial : ℕ) : K) * (es a k - es b k) * y ^ k
        = (A : K) * (((k.factorial : ℕ) : K) * (es a k - es b k)) * y ^ k := by
      rw [hc]; ring
    rw [ht, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, hvy]
    have h1 := valuation_natCast_nonneg v (K := K) A
    have h2 := hk k hkr
    have h3 : (((κ - (r' : ℚ) * m : ℚ)) : WithTop ℚ)
        ≤ ((0 : ℚ) : WithTop ℚ) + ((κ : ℚ) : WithTop ℚ) + k • (((-m : ℚ)) : WithTop ℚ) := by
      rw [← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe,
        nsmul_eq_mul]
      have : (k : ℚ) * m ≤ (r' : ℚ) * m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkr) hm
      linarith
    refine h3.trans (add_le_add (add_le_add ?_ h2) le_rfl)
    simpa using h1
  have hvQ : v (∏ i, (1 + b i * y)) ≤ 0 := by
    refine valuation_prod_nonpos v _ _ fun i _ => ?_
    have hby : v (b i * y) < v 1 := by
      rw [AddValuation.map_mul, hvy, AddValuation.map_one]
      calc v (b i) + (((-m : ℚ)) : WithTop ℚ) ≤ (C : WithTop ℚ) + (((-m : ℚ)) : WithTop ℚ) :=
            add_le_add (hb i) le_rfl
        _ < 0 := by
            rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
            linarith
    rw [AddValuation.map_add_of_distinct_val v (ne_of_gt hby)]
    exact (min_le_left _ _).trans (by rw [AddValuation.map_one])
  have hup : v D ≤ v ((r'.factorial : ℕ) : K) := by
    rw [hDQ, AddValuation.map_neg, AddValuation.map_mul]
    exact add_le_of_nonpos_right hvQ
  have key := hlow.trans hup
  revert key hfin
  cases h : v ((r'.factorial : ℕ) : K) with
  | top => intro hfin _; simp at hfin
  | coe c =>
    intro hfin key
    rw [← WithTop.coe_add, WithTop.coe_lt_coe] at hfin
    rw [WithTop.coe_le_coe] at key
    linarith

theorem finalLeaf_holds : FinalLeaf v := newton_bound_valuation_holds v

end NewtonIdentityPowerSums
end G
end PadicSections
