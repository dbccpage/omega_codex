import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries

variable {σ K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Fintype σ] [CommRing K]

theorem lex_gt {e e0 : σ →₀ ℕ} (w : σ → ℕ) (hlt : toLex e0 < toLex e)
    (hw : ∀ i, ∑ k ∈ Finset.univ.filter (i < ·), w k * e0 k < w i) :
    ∑ k, w k * e0 k < ∑ k, w k * e k := by
  classical
  obtain ⟨i, hi1, hi2⟩ := Finsupp.lex_def.mp hlt
  simp only [ofLex_toLex] at hi1 hi2
  have hA : ∑ k, w k * e0 k = ∑ k, (if k ≤ i then w k * e0 k else 0) +
      ∑ k ∈ Finset.univ.filter (i < ·), w k * e0 k := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_or_gt k i with h | h
    · rw [if_pos h, if_neg (not_lt.mpr h)]; simp
    · rw [if_neg (not_le.mpr h), if_pos h]; simp
  have hB : ∑ k, (if k ≤ i then w k * e0 k else 0) + w i ≤ ∑ k, w k * e k := by
    have : ∑ k, (if k ≤ i then w k * e0 k else 0) + w i =
        ∑ k, ((if k ≤ i then w k * e0 k else 0) + if k = i then w i else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    rw [this]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases lt_trichotomy k i with h | h | h
    · rw [if_pos h.le, if_neg (ne_of_lt h), hi1 k h]; simp
    · subst h; simp only [le_refl, if_true]
      have : e0 k + 1 ≤ e k := hi2
      nlinarith
    · rw [if_neg (not_le.mpr h), if_neg (ne_of_gt h)]; simp
  have := hw i
  omega

omit [LinearOrder σ] [WellFoundedGT σ] in
theorem coeff_subst_pow (w : σ → ℕ) (hw : ∀ i, 0 < w i) (G : MvPowerSeries σ K) (m : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) m) (subst (fun i => (X 0 : MvPowerSeries (Fin 1) K) ^ w i) G) =
      ∑ᶠ e : σ →₀ ℕ, if ∑ i, w i * e i = m then coeff e G else 0 := by
  classical
  have ha : HasSubst (fun i => (X 0 : MvPowerSeries (Fin 1) K) ^ w i) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [map_pow, constantCoeff_X, zero_pow (hw i).ne']
  rw [coeff_subst ha]
  refine finsum_congr fun e => ?_
  have hp : (e.prod fun s k => ((X 0 : MvPowerSeries (Fin 1) K) ^ w s) ^ k) =
      (X 0 : MvPowerSeries (Fin 1) K) ^ (∑ i, w i * e i) := by
    rw [Finsupp.prod]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    rw [Finsupp.notMem_support_iff.mp hk, mul_zero]
  rw [hp, X_pow_eq, coeff_monomial]
  by_cases h : ∑ i, w i * e i = m
  · rw [if_pos (by rw [h]), if_pos h, smul_eq_mul, mul_one]
  · rw [if_neg, if_neg h, smul_zero]
    intro h'
    exact h ((Finsupp.single_injective (0 : Fin 1)) h').symm

theorem weight_subst {G : MvPowerSeries σ K} (hG : G ≠ 0) :
    ∃ D : ℕ, ∀ w : σ → ℕ, (∀ i, 0 < w i) → (∀ i j, i < j → w j * (D + 1) ≤ w i) →
      subst (fun i => (X 0 : MvPowerSeries (Fin 1) K) ^ w i) G ≠ 0 := by
  classical
  obtain ⟨e0, he0⟩ := exists_finsupp_eq_lexOrder_of_ne_zero hG
  have hc : coeff e0 G ≠ 0 := coeff_ne_zero_of_lexOrder he0.symm
  refine ⟨∑ k, e0 k, fun w hw0 hw h => ?_⟩
  have hwi : ∀ i, ∑ k ∈ Finset.univ.filter (i < ·), w k * e0 k < w i := by
    intro i
    have h1 : (∑ k ∈ Finset.univ.filter (i < ·), w k * e0 k) * ((∑ k, e0 k) + 1) ≤
        w i * ∑ k, e0 k := by
      rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ k ∈ Finset.univ.filter (i < ·), w k * e0 k * ((∑ k, e0 k) + 1)
          ≤ ∑ k ∈ Finset.univ.filter (i < ·), w i * e0 k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have := hw i k (Finset.mem_filter.mp hk).2
            nlinarith
        _ ≤ ∑ k, w i * e0 k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have := hw0 i
    by_contra hcon
    have h2 := Nat.mul_le_mul_right ((∑ k, e0 k) + 1) (not_lt.mp hcon)
    nlinarith
  have hcoef := coeff_subst_pow w hw0 G (∑ k, w k * e0 k)
  rw [finsum_eq_single _ e0, if_pos rfl, h, map_zero] at hcoef
  · exact hc hcoef.symm
  · intro e he
    split_ifs with hs
    · by_contra hce
      have hle : lexOrder G ≤ toLex e := lexOrder_le_of_coeff_ne_zero hce
      rw [he0] at hle
      have hlt : toLex e0 < toLex e := lt_of_le_of_ne (WithTop.coe_le_coe.mp hle)
        (fun h' => he (toLex.injective h').symm)
      have := lex_gt w hlt hwi
      omega
    · rfl

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
