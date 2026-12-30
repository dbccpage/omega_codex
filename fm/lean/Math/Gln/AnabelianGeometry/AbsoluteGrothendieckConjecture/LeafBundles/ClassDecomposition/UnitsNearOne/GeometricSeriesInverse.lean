import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.UnitsNearOne.Weights

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open MvPowerSeries Finset.HasAntidiagonal Filter

noncomputable section

variable {σ : Type*} {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem coeff_pow_low {g : MvPowerSeries σ K} (hg : constantCoeff g = 0) {N : ℕ}
    {J : σ →₀ ℕ} (hJ : J.degree < N) : coeff J (g ^ N) = 0 := by
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast hJ) (le_order_pow_of_constantCoeff_eq_zero N hg)

theorem coeff_inv_one_sub_eq_coeff_geom_sum {g : MvPowerSeries σ K} (hg : constantCoeff g = 0) {N : ℕ}
    {I : σ →₀ ℕ} (hI : I.degree < N) :
    coeff I (1 - g)⁻¹ = coeff I (∑ m ∈ Finset.range N, g ^ m) := by
  classical
  set u := (1 - g)⁻¹ with hu_def
  set s := ∑ m ∈ Finset.range N, g ^ m with hs_def
  have hu : u * (1 - g) = 1 :=
    MvPowerSeries.inv_mul_cancel _ (by simp [hg])
  have geom : s * (1 - g) = 1 - g ^ N := geom_sum_mul_neg g N
  have hdiff : u - s = u * g ^ N := by linear_combination s * hu - u * geom
  have hz : coeff I (u * g ^ N) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hI' : q.1 + q.2 = I := mem_antidiagonal.mp hq
    have hdeg : q.2.degree < N := by
      have : I.degree = q.1.degree + q.2.degree := by rw [← hI', map_add]
      omega
    rw [coeff_pow_low hg hdeg, mul_zero]
  have := congrArg (coeff I) hdiff
  rw [map_sub, hz, sub_eq_zero] at this
  exact this

theorem isRestricted_inv_one_sub (c : σ → ℝ) (hc : ∀ i, 0 ≤ c i) {g : MvPowerSeries σ K}
    (hg0 : constantCoeff g = 0) (hgr : IsRestricted c g)
    (hgw : ∀ I, ‖coeff I g‖ * I.prod (c · ^ ·) ≤ 1 / 2) :
    IsRestricted c (1 - g)⁻¹ := by
  classical
  unfold IsRestricted
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set sM := ∑ m ∈ Finset.range M, g ^ m with hsM
  have hsr : IsRestricted c sM := by
    have hmem : sM ∈ MvPowerSeries.IsRestricted.subring (R := K) c :=
      Subring.sum_mem _ fun m _ => Subring.pow_mem _ hgr m
    exact hmem
  have hev := (NormedAddGroup.tendsto_nhds_zero.mp hsr) ε hε
  filter_upwards [hev] with I hI
  have hw0 : 0 ≤ I.prod (c · ^ ·) := polyradius_pow_nonneg c hc I
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hw0)] at hI ⊢
  set N := max M (I.degree + 1) with hN
  have hMN : M ≤ N := le_max_left _ _
  have hIN : I.degree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [coeff_inv_one_sub_eq_coeff_geom_sum hg0 hIN, ← Finset.sum_range_add_sum_Ico _ hMN, map_add]
  have htail : ‖coeff I (∑ m ∈ Finset.Ico M N, g ^ m)‖ * I.prod (c · ^ ·) ≤ (1 / 2 : ℝ) ^ M := by
    refine weight_sum_le c _ _ (pow_nonneg (by norm_num) M) hc (fun m hm J => ?_) I
    refine (weight_pow_le_half_pow c hc hgw m J).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Ico.mp hm).1
  calc ‖coeff I sM + coeff I (∑ m ∈ Finset.Ico M N, g ^ m)‖ * I.prod (c · ^ ·)
      ≤ max ‖coeff I sM‖ ‖coeff I (∑ m ∈ Finset.Ico M N, g ^ m)‖ * I.prod (c · ^ ·) :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hw0
    _ = max (‖coeff I sM‖ * I.prod (c · ^ ·))
          (‖coeff I (∑ m ∈ Finset.Ico M N, g ^ m)‖ * I.prod (c · ^ ·)) :=
        max_mul_of_nonneg _ _ hw0
    _ < ε := max_lt hI (lt_of_le_of_lt htail hM)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
