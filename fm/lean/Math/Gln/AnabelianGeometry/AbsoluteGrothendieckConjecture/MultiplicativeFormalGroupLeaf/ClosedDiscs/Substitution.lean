import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Estimates

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ Filter Topology Finsupp

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

theorem norm_coeff_pow_le_one_and_eq_zero_of_lt (g : MvPowerSeries (Fin 1) Cp) (hg0 : constantCoeff g = 0)
    (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) (k : ℕ) :
    ∀ m, ‖oneVarMvSeriesCoeff (g ^ k) m‖ ≤ 1 ∧ (m < k → oneVarMvSeriesCoeff (g ^ k) m = 0) := by
  induction k with
  | zero =>
    intro m
    refine ⟨?_, fun h => absurd h (Nat.not_lt_zero m)⟩
    rw [pow_zero, oneVarMvSeriesCoeff, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro m
    have e : oneVarMvSeriesCoeff (g ^ (k + 1)) m =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, oneVarMvSeriesCoeff g ij.1 * oneVarMvSeriesCoeff (g ^ k) ij.2 := by
      rw [pow_succ', oneVarMvSeriesCoeff, coeff_single_mul_eq_sum_antidiagonal]
    refine ⟨?_, fun hm => ?_⟩
    · rw [e]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (hg1 _) (norm_nonneg _) (ih _).1
    · rw [e]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rcases Nat.eq_zero_or_pos ij.1 with h | h
      · rw [h, oneVarMvSeriesCoeff, single_zero, coeff_zero_eq_constantCoeff_apply, hg0, zero_mul]
      · rw [(ih ij.2).2 (by omega), mul_zero]

theorem subst_c (g : MvPowerSeries (Fin 1) Cp) (hg0 : constantCoeff g = 0)
    (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) (f : MvPowerSeries (Fin 1) Cp) (m : ℕ) :
    oneVarMvSeriesCoeff (subst (fun _ : Fin 1 => g) f) m =
      ∑ n ∈ Finset.range (m + 1), oneVarMvSeriesCoeff f n * oneVarMvSeriesCoeff (g ^ n) m := by
  have ha : HasSubst (fun _ : Fin 1 => g) := hasSubst_of_constantCoeff_zero fun _ => hg0
  rw [oneVarMvSeriesCoeff, coeff_subst ha,
    finsum_eq_sum_of_support_subset _ (s := (Finset.range (m + 1)).map natEquivOneVarExponent.toEmbedding) ?_]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    show coeff (single 0 n) f • coeff (single 0 m) ((single (0 : Fin 1) n).prod _) = _
    rw [prod_single_index (by simp), smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
      Finset.mem_range]
    refine ⟨d 0, ?_, (finOne_eq_single d).symm⟩
    by_contra h
    apply hd
    have hdd : (d.prod fun _ e => g ^ e) = g ^ (d 0) := by
      conv_lhs => rw [finOne_eq_single d]
      rw [prod_single_index (by simp)]
    rw [hdd, show coeff (single 0 m) (g ^ d 0) = 0 from (norm_coeff_pow_le_one_and_eq_zero_of_lt g hg0 hg1 (d 0) m).2 (by omega),
      smul_zero]

theorem subst_c_le (r : ℝ) (hr0 : 0 ≤ r) (g : MvPowerSeries (Fin 1) Cp)
    (hg0 : constantCoeff g = 0) (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) (f : MvPowerSeries (Fin 1) Cp)
    (m : ℕ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ n ≤ m, ‖oneVarMvSeriesCoeff f n‖ * r ^ m ≤ K) :
    ‖oneVarMvSeriesCoeff (subst (fun _ : Fin 1 => g) f) m‖ * r ^ m ≤ K := by
  rcases (pow_nonneg hr0 m).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hK
  rw [← le_div_iff₀ h0, subst_c g hg0 hg1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hK h0.le)
    fun n hn => ?_
  rw [norm_mul, le_div_iff₀ h0]
  calc ‖oneVarMvSeriesCoeff f n‖ * ‖oneVarMvSeriesCoeff (g ^ n) m‖ * r ^ m ≤ ‖oneVarMvSeriesCoeff f n‖ * 1 * r ^ m := by
        gcongr
        exact (norm_coeff_pow_le_one_and_eq_zero_of_lt g hg0 hg1 n m).1
    _ ≤ K := by rw [mul_one]; exact h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))

theorem subst_integral_mem_tateAlgebra_and_gaussNorm_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (g : MvPowerSeries (Fin 1) Cp)
    (hg0 : constantCoeff g = 0) (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    subst (fun _ : Fin 1 => g) f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (subst (fun _ : Fin 1 => g) f) ≤
        polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  have ht := (mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf
  refine ⟨?_, ?_⟩
  · rw [mem_tateAlgebraEqualRadius_iff_tendsto]
    have hev : ∀ ε > 0, ∀ᶠ m in atTop,
        ‖oneVarMvSeriesCoeff (subst (fun _ : Fin 1 => g) f) m‖ * r ^ m ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds hε))
      set K := ∑ n ∈ Finset.range N, ‖oneVarMvSeriesCoeff f n‖
      have hK := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K)
      rw [mul_zero] at hK
      filter_upwards [hK.eventually (Iic_mem_nhds hε)] with m hm
      refine subst_c_le r hr0 g hg0 hg1 f m ε hε.le fun n hnm => ?_
      by_cases hnN : N ≤ n
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hnm)
          (norm_nonneg _)).trans (hN n hnN)
      · have hle : ‖oneVarMvSeriesCoeff f n‖ ≤ K :=
          Finset.single_le_sum (f := fun n => ‖oneVarMvSeriesCoeff f n‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_range.2 (not_le.1 hnN))
        exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 m)).trans hm
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m =>
      lt_of_lt_of_le ha (by positivity), fun a ha => ?_⟩
    filter_upwards [hev (a / 2) (half_pos ha)] with m hm
    linarith
  · refine discGaussNorm_le_of_forall_coeff r _ (discGaussNorm_nonneg r f) _ fun m => ?_
    refine subst_c_le r hr0 g hg0 hg1 f m _ (discGaussNorm_nonneg r f) fun n hnm => ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hnm)
      (norm_nonneg _)).trans (norm_oneVarCoeff_mul_pow_le_gaussNorm r f hf n)

theorem subst_isom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (g g' : MvPowerSeries (Fin 1) Cp)
    (hg0 : constantCoeff g = 0) (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1)
    (hg0' : constantCoeff g' = 0) (hg1' : ∀ n, ‖oneVarMvSeriesCoeff g' n‖ ≤ 1)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r)
    (hinv : subst (fun _ : Fin 1 => g') (subst (fun _ : Fin 1 => g) f) = f) :
    subst (fun _ : Fin 1 => g) f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (subst (fun _ : Fin 1 => g) f) =
        polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  obtain ⟨h1, h2⟩ := subst_integral_mem_tateAlgebra_and_gaussNorm_le r hr0 hr1 g hg0 hg1 f hf
  refine ⟨h1, le_antisymm h2 ?_⟩
  have h3 := (subst_integral_mem_tateAlgebra_and_gaussNorm_le r hr0 hr1 g' hg0' hg1' _ h1).2
  rwa [hinv] at h3

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
