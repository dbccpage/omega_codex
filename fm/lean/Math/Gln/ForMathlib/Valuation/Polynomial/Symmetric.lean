import Gln.ForMathlib.Valuation.LinearAlgebra.ProjectiveReduction
import Gln.ForMathlib.Valuation.Polynomial.Basic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset

open scoped Pointwise

namespace Finset

variable {R : Type*} [CommRing R] {s : Finset R}

theorem esymm_val (s : Finset R) (j : ℕ) :
    s.val.esymm j = ∑ t ∈ s.powersetCard j, ∏ x ∈ t, x := by
  simpa using esymm_map_val id s j

theorem esymm_mem {S : Subring R} (mem : ∀ x ∈ s, x ∈ S) (j : ℕ) : s.val.esymm j ∈ S := by
  rw [esymm_val]
  exact sum_mem fun t ht ↦ prod_mem fun x hx ↦ mem x ((mem_powersetCard.1 ht).1 hx)

theorem esymm_mem_pow {I : Ideal R} (mem : ∀ x ∈ s, x ∈ I) (j : ℕ) : s.val.esymm j ∈ I ^ j := by
  rw [esymm_val]
  refine sum_mem fun t ht ↦ ?_
  obtain ⟨subset, rfl⟩ := mem_powersetCard.1 ht
  simpa using Ideal.prod_mem_prod fun x (hx : x ∈ t) ↦ mem x (subset hx)

theorem map_esymm_of_mapsTo {σ : R →+* R} (injective : Function.Injective σ)
    (mapsTo : ∀ x ∈ s, σ x ∈ s) (j : ℕ) : σ (s.val.esymm j) = s.val.esymm j := by
  have permutes : s.map ⟨σ, injective⟩ = s := map_eq_of_subset (by simpa [subset_iff] using mapsTo)
  conv_rhs => rw [← permutes, map_val, esymm_map_val]
  simp [esymm_val]

end Finset

open Polynomial in
theorem IsIntegral.of_esymm {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {s : Multiset R}
    {x : R} (mem : x ∈ s) (integral : ∀ j, IsIntegral A (s.esymm j)) : IsIntegral A x := by
  nontriviality R
  have degree_eq := natDegree_multiset_prod_X_sub_C_eq_card s
  have root : (s.map (X - C ·)).prod.eval x = 0 :=
    dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ mem))
  refine .of_aeval_monic_of_isIntegral_coeff (monic_multisetProd_X_sub_C s)
    (degree_eq.trans_ne (Multiset.card_pos_iff_exists_mem.2 ⟨x, mem⟩).ne')
    (root ▸ isIntegral_zero) fun j ↦ ?_
  rcases le_or_gt j s.card with le | lt
  · rw [s.prod_X_sub_C_coeff le]
    exact (isIntegral_one.neg.pow _).mul (integral _)
  · rw [coeff_eq_zero_of_natDegree_lt (degree_eq.trans_lt lt)]
    exact isIntegral_zero

namespace Valuation

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
  {s : Finset R}

theorem map_esymm_le (s : Finset R) (j : ℕ) : v (s.val.esymm j) ≤ s.sup v ^ j := by
  rw [esymm_val]
  refine v.map_sum_le fun t ht ↦ ?_
  obtain ⟨hts, rfl⟩ := mem_powersetCard.mp ht
  rw [map_prod]
  exact prod_le_pow_card _ _ _ fun a ha ↦ le_sup (hts ha)

open Polynomial in
theorem exists_pow_le_map_esymm {s : Multiset R} {x : R} (mem : x ∈ s) :
    ∃ j ∈ Icc 1 s.card, v x ^ j ≤ v (s.esymm j) := by
  obtain zero | pos := eq_zero_or_pos (v x)
  · exact ⟨1, mem_Icc.2 ⟨le_rfl, Multiset.card_pos_iff_exists_mem.2 ⟨x, mem⟩⟩, by simp [zero]⟩
  by_contra! lt
  set n := s.card
  let t (i) := (-1) ^ (i + 1) * (s.esymm (i + 1) * x ^ (n - (i + 1)))
  have root : (s.map (X - C ·)).prod.IsRoot x :=
    dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ mem))
  have vieta : ∑ i ∈ range n, t i = -x ^ n := by
    simpa [s.prod_X_sub_X_eq_sum_esymm, eval_finsetSum, sum_range_succ', add_eq_zero_iff_eq_neg,
      show s.esymm 0 = 1 by simp [Multiset.esymm]]
      using root
  have small (i) (hi : i ∈ range n) : v (t i) < v x ^ n := by
    simpa [t, pow_mul_pow_sub _ (mem_range.1 hi)] using
      mul_lt_mul_of_pos_right (lt (i + 1) (by simpa using hi)) (pow_pos pos (n - (i + 1)))
  simpa [vieta] using v.map_sum_lt (pow_pos pos n).ne' small

open scoped Nat in
theorem sup_pow_eq_sup_esymm (s : Finset R) :
    s.sup v ^ (#s)! = (Icc 1 #s).sup fun j : ℕ ↦ v (s.val.esymm j ^ ((#s)! / j)) := by
  have pow_eq (j : ℕ) (hj : j ∈ Icc 1 #s) : s.sup v ^ (#s)! = (s.sup v ^ j) ^ ((#s)! / j) := by
    rw [← pow_mul, Nat.mul_div_cancel' (Nat.dvd_factorial (mem_Icc.1 hj).1 (mem_Icc.1 hj).2)]
  refine le_antisymm ?_ (Finset.sup_le fun j hj ↦ ?_)
  · obtain rfl | nonempty := s.eq_empty_or_nonempty
    · simp
    obtain ⟨a, ha, largest⟩ := s.exists_mem_eq_sup nonempty v
    obtain ⟨j, hj, le⟩ := v.exists_pow_le_map_esymm (s := s.val) ha
    refine le_sup_of_le hj ?_
    grw [pow_eq j hj, largest, le, map_pow]
  · grw [map_pow, v.map_esymm_le, pow_eq j hj]

theorem sup_finsetProd {ι : Type*} [DecidableEq R] (s : Finset ι) (A : ι → Finset R) :
    (∏ i ∈ s, A i).sup v = ∏ i ∈ s, (A i).sup v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp only [prod_cons, ← ih, sup_mul_left, map_mul, sup_mul₀_sup]

end Valuation

theorem IsLeast.mul_sup_prod {Γ ι : Type*} [LinearOrderedCommGroupWithZero Γ] {s : Finset ι}
    {f : ι → Γ} {μ : Γ}
    (least : IsLeast (f '' s) μ) : μ * (s.powersetCard (#s - 1)).sup (·.prod f) = s.prod f := by
  classical
  obtain ⟨i, hi : i ∈ s, rfl⟩ := least.1
  have mem : s.erase i ∈ s.powersetCard (#s - 1) := by simp [hi, erase_subset]
  refine le_antisymm ?_ (by grw [← le_sup mem, mul_prod_erase s f hi])
  obtain ⟨t, ht, sup_eq⟩ := exists_mem_eq_sup _ ⟨_, mem⟩ (·.prod f)
  obtain ⟨l, hl, rfl⟩ : ∃ l ∉ t, insert l t = s :=
    exists_eq_insert_iff.2 (by grind [card_pos.2 ⟨i, hi⟩])
  grw [sup_eq, least.2 ⟨l, by simp, rfl⟩, prod_insert hl]
