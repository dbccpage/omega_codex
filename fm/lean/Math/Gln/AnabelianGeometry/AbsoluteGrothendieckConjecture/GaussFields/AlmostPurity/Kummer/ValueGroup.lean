import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.ValuationEstimates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Statement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

theorem withTop_coe_real_le_coe {a b : ℝ} (h : a ≤ b) : (a : WithTop ℝ) ≤ (b : WithTop ℝ) :=
  WithTop.coe_le_coe.mpr h

theorem exists_val_eq_of_finite_galois (C K : Subfield N) [FiniteDimensional K N] [IsGalois K N]
    (hroot : ∀ c ∈ (C : Set N), ∀ n : ℕ, 0 < n → ∃ d ∈ (C : Set N), d ^ n = c)
    (hK : ∀ x ∈ (K : Set N), x ≠ 0 → ∃ c ∈ (C : Set N), v c = v x)
    (hv : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) (z : N) (hz : z ≠ 0) :
    ∃ c ∈ (C : Set N), v c = v z := by
  classical
  have hprod : ∀ s : Finset (N ≃ₐ[K] N), v (∏ σ ∈ s, σ z) = s.card • v z := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, v.map_mul, ih, hv, Finset.card_insert_of_notMem ha, succ_nsmul]
    exact add_comm _ _
  set n := Fintype.card (N ≃ₐ[K] N) with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hnorm := Algebra.norm_eq_prod_automorphisms K z
  have hne : algebraMap K N (Algebra.norm K z) ≠ 0 := by
    rw [hnorm, Finset.prod_ne_zero_iff]
    intro σ _; exact (map_ne_zero σ).mpr hz
  have hmem : algebraMap K N (Algebra.norm K z) ∈ (K : Set N) := (Algebra.norm K z).2
  obtain ⟨c, hcC, hc⟩ := hK _ hmem hne
  rw [hnorm, hprod, Finset.card_univ] at hc
  obtain ⟨d, hdC, hd⟩ := hroot c hcC n hn0
  refine ⟨d, hdC, ?_⟩
  obtain ⟨r, hr⟩ := exists_real_addValuation_of_ne_zero v hz
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero, hr, ← WithTop.coe_nsmul] at hc
    exact WithTop.top_ne_coe hc
  have hd0 : d ≠ 0 := by intro h0; rw [h0, zero_pow hn0.ne'] at hd; exact hc0 hd.symm
  obtain ⟨s, hs⟩ := exists_real_addValuation_of_ne_zero v hd0
  have h1 := addValuation_pow_eq_coe v hs n
  rw [hd, hc, hr, ← WithTop.coe_nsmul, nsmul_eq_mul] at h1
  have h2 : (n : ℝ) * r = n * s := by exact_mod_cast h1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [hs, hr]; congr 1
  exact (mul_left_cancel₀ hn' h2).symm

theorem le_addValuation_pow_of_nonneg {t : N} {β : ℝ} (hβ : 0 ≤ β) (ht : (β : WithTop ℝ) ≤ v t) {k : ℕ}
    (hk : 0 < k) : (β : WithTop ℝ) ≤ v (t ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ht0 : 0 ≤ v t := le_trans (by exact_mod_cast hβ) ht
  rw [pow_succ]
  simpa using add_le_addValuation_mul_withTop v (nonneg_pow v ht0 j) ht

theorem one_add_le_addValuation_frobenius_add_sub (p : ℕ) [hp : Fact p.Prime] (hvp : (1 : WithTop ℝ) ≤ v (p : N)) {s t : N}
    {β : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ v s) (ht : (β : WithTop ℝ) ≤ v t) :
    ((1 + β : ℝ) : WithTop ℝ) ≤ v ((s + t) ^ p - s ^ p - t ^ p) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
  have h := add_pow s t p
  rw [hq, Finset.sum_range_succ, Finset.sum_range_succ'] at h
  have key : (s + t) ^ p - s ^ p - t ^ p = ∑ i ∈ Finset.range q,
      s ^ (i + 1) * t ^ (q + 1 - (i + 1)) * (((q + 1).choose (i + 1) : ℕ) : N) := by
    rw [hq, h]; simp
  rw [key]
  apply le_addValuation_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hc : (1 : WithTop ℝ) ≤ v (((q + 1).choose (i + 1) : ℕ) : N) := by
    rw [← hq]; exact choose_val v p hvp (Nat.succ_ne_zero i) (by omega)
  have h2 := add_le_addValuation_mul_withTop v (add_le_addValuation_mul_withTop v (nonneg_pow v hs (i + 1))
    (le_addValuation_pow_of_nonneg v hβ ht (k := q + 1 - (i + 1)) (by omega))) hc
  rw [zero_add] at h2
  rw [WithTop.coe_add, WithTop.coe_one, add_comm]; exact h2

theorem exists_mul_pow_sub_one_val_improve (p : ℕ) [hp : Fact p.Prime] (C K : Subfield N)
    (hC : isRootClosedConstantSet p v (C : Set N)) (hCK : C ≤ K) (δ : ℝ)
    (hPow : integralIsPthPowerMod p v (K : Set N) δ) (α : ℚ) (hα : 0 < α) (W : N) (hW : W ∈ K)
    (hWv : ((α : ℝ) : WithTop ℝ) ≤ v (W - 1)) :
    ∃ u ∈ K, u ≠ 0 ∧ ((min ((α : ℝ) + δ) (1 + (α : ℝ) / p) : ℝ) : WithTop ℝ) ≤
      v (W * u ^ p - 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hvp : (1 : WithTop ℝ) ≤ v (p : N) := by rw [hC.2.2.2]; rfl
  obtain ⟨l, hlC, hlv⟩ := hC.2.2.1 (α / p)
  have hlK : l ∈ K := hCK hlC
  have hlp : v (l ^ p) = ((α : ℝ) : WithTop ℝ) := by
    rw [addValuation_pow_eq_coe v hlv]; congr 1; push_cast; field_simp
  have hl0 : l ≠ 0 := ne_zero_of_val v hlv
  set a := (W - 1) / l ^ p with ha_def
  have ha0 : 0 ≤ v a := by
    have := coe_sub_le_addValuation_div v hWv hlp; rwa [sub_self, WithTop.coe_zero] at this
  have haK : a ∈ K := K.div_mem (K.sub_mem hW K.one_mem) (K.pow_mem hlK p)
  obtain ⟨b, hbK, hb0, hb⟩ := hPow a haK ha0
  set t := l * b with ht_def
  have hαp : (0 : ℝ) ≤ (α : ℝ) / p := by positivity
  have ht : (((α : ℝ) / p : ℝ) : WithTop ℝ) ≤ v t := by
    have := add_le_addValuation_mul_withTop v (le_of_eq hlv.symm) hb0
    rw [add_zero] at this; convert this using 2; push_cast; ring
  have htpos : (0 : WithTop ℝ) < v t :=
    lt_of_lt_of_le (by exact_mod_cast (by positivity : (0 : ℝ) < (α : ℝ) / p)) ht
  have hU : v (1 + t) = ((0 : ℝ) : WithTop ℝ) := by
    apply val_eq_of_close v (x := 1) (by rw [v.map_one]; rfl)
    simpa using htpos
  have hU0 : (1 + t) ≠ 0 := ne_zero_of_val v hU
  refine ⟨(1 + t)⁻¹, K.inv_mem (K.add_mem K.one_mem (K.mul_mem hlK hbK)), inv_ne_zero hU0, ?_⟩
  have hUp : v (((1 + t) ^ p)⁻¹) = ((0 : ℝ) : WithTop ℝ) := by
    rw [addValuation_inv_eq_coe v (addValuation_pow_eq_coe v hU p)]; simp
  have hWa : W - 1 = l ^ p * a := by rw [ha_def, mul_div_cancel₀ _ (pow_ne_zero p hl0)]
  have e : W * ((1 + t)⁻¹) ^ p - 1 =
      (l ^ p * (a - b ^ p) - ((1 + t) ^ p - 1 ^ p - t ^ p)) * (((1 + t) ^ p)⁻¹) := by
    have hUp0 : (1 + t) ^ p ≠ 0 := pow_ne_zero p hU0
    rw [inv_pow]
    field_simp
    rw [ht_def, mul_pow]
    linear_combination hWa
  rw [e]
  have h1 : (((α : ℝ) + δ : ℝ) : WithTop ℝ) ≤ v (l ^ p * (a - b ^ p)) :=
    coe_add_le_addValuation_mul v (le_of_eq hlp.symm) hb
  have h2 := one_add_le_addValuation_frobenius_add_sub v p hvp hαp (by rw [v.map_one]) ht
  have h3 : ((min ((α : ℝ) + δ) (1 + (α : ℝ) / p) : ℝ) : WithTop ℝ) ≤
      v (l ^ p * (a - b ^ p) - ((1 + t) ^ p - 1 ^ p - t ^ p)) :=
    le_addValuation_sub v (le_trans (withTop_coe_real_le_coe (min_le_left _ _)) h1)
      (le_trans (withTop_coe_real_le_coe (min_le_right _ _)) h2)
  have := coe_add_le_addValuation_mul v h3 (le_of_eq hUp.symm)
  simpa using this

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
