import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

theorem valuation_eq_one_of_pow_eq_self₄ {F : Type} [Field F] (v : ValuationSubring F) {q : ℕ} (hq : 2 ≤ q)
    {c : F} (hc : c ^ q = c) (hc0 : c ≠ 0) : v.valuation c = 1 := by
  have h1 : c ^ (q - 1) = 1 := by
    have : c * c ^ (q - 1) = c * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), hc]
    exact mul_left_cancel₀ hc0 this
  have h2 : v.valuation c ^ (q - 1) = 1 := by rw [← map_pow, h1, map_one]
  have hq1 : q - 1 ≠ 0 := by omega
  rcases lt_trichotomy (v.valuation c) 1 with h | h | h
  · exact absurd h2 (pow_lt_one₀ zero_le h hq1).ne
  · exact h
  · exact absurd h2 (one_lt_pow₀ h hq1).ne'

theorem valuation_le_one_of_pow_eq_self {F : Type} [Field F] (v : ValuationSubring F) {q : ℕ} (hq : 2 ≤ q)
    {c : F} (hc : c ^ q = c) : v.valuation c ≤ 1 := by
  by_cases hc0 : c = 0
  · rw [hc0, map_zero]; exact zero_le
  · exact (valuation_eq_one_of_pow_eq_self₄ v hq hc hc0).le

theorem mem_valuationSubring_of_monic_root₄ {F : Type} [Field F] (v : ValuationSubring F) (P : F[X])
    (hm : P.Monic) (hc : ∀ i, v.valuation (P.coeff i) ≤ 1) (x : F) (hx : P.eval x = 0) : x ∈ v := by
  rw [← v.valuation_le_one_iff]
  by_cases hn : P.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have : c = 1 := by rw [Monic, leadingCoeff_C] at hm; exact hm
    subst this
    simp at hx
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hx
  have hx2 := congrArg v.valuation hx
  rw [Valuation.map_neg, map_pow] at hx2
  by_contra hf
  have hf : 1 < v.valuation x := lt_of_not_ge hf
  refine ne_of_lt (Valuation.map_sum_lt _ ?_ ?_) hx2
  · simp [hn, (hf.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro i hi
    exact mul_lt_of_le_one_of_lt (hc i) (pow_lt_pow_right₀ hf hi)

theorem exists_pow_eq_self_valuation_sub_lt {F : Type} [Field F] [IsAlgClosed F] (v : ValuationSubring F) {q : ℕ}
    (hq : 2 ≤ q) {x : F} (hx : x ∈ v) (hxq : v.valuation (x ^ q - x) < 1) :
    ∃ c : F, c ^ q = c ∧ v.valuation (x - c) < 1 := by
  set f : F[X] := X ^ q - X with hfdef
  have hdeg : (X : F[X]).degree < ((q : ℕ) : WithBot ℕ) := by
    rw [degree_X]; exact_mod_cast (by omega : 1 < q)
  have hm : f.Monic := monic_X_pow_sub hdeg
  have hs : f.Splits := IsAlgClosed.splits f
  have he := hs.eval_eq_prod_roots_of_monic hm x
  have hev : f.eval x = x ^ q - x := by simp [hfdef]
  by_contra hno
  have hno' : ∀ c, c ^ q = c → ¬ v.valuation (x - c) < 1 := fun c hc h => hno ⟨c, hc, h⟩
  have hone : ∀ c ∈ f.roots, v.valuation (x - c) = 1 := by
    intro c hc
    have hr : c ^ q - c = 0 := by
      have := (mem_roots hm.ne_zero).1 hc
      simpa [hfdef] using this
    have hcq : c ^ q = c := sub_eq_zero.1 hr
    have hcv : c ∈ v := (v.valuation_le_one_iff c).1 (valuation_le_one_of_pow_eq_self v hq hcq)
    have hle : v.valuation (x - c) ≤ 1 := (v.valuation_le_one_iff _).2 (sub_mem hx hcv)
    exact le_antisymm hle (not_lt.1 (hno' c hcq))
  have hprod : v.valuation ((f.roots.map (x - ·)).prod) = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hy
    exact hone c hc
  rw [← he, hev] at hprod
  exact (ne_of_lt hxq) hprod

end HR
end G
end PadicSections
