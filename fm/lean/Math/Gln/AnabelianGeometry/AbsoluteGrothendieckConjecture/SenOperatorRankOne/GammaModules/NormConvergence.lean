import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.CocycleDerivative

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem levelRadius_pos (n : ℕ) : 0 < AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem cocycleDiffQuotEntry_lim (hc : diffQuotCauchy) (hp3 : 3 ≤ p) {m0 : ℕ}
    {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isGammaModuleCocycle p R m0 U) (i j : Fin R)
    (m : ℕ) : ∃ L : ℂ_[p], Tendsto (fun b => oneVarMvSeriesCoeff (cocycleDiffQuotEntry U b i j) m) (𝓝[≠] 1) (𝓝 L) := by
  haveI := AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.padicInt_nhdsNE_one_neBot₂ (p := p)
  obtain ⟨c, hcn⟩ := hc p hp3 R m0 U hG
  obtain ⟨δ0, -, -, hcau⟩ := hcn 0
  have hrm : 0 < AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p 0 ^ m := pow_pos (levelRadius_pos 0) m
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨NeBot.map inferInstance _, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := hcau (ε / 2 * AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p 0 ^ m) (by positivity)
  refine ⟨(fun b => oneVarMvSeriesCoeff (cocycleDiffQuotEntry U b i j) m) '' {b | b ≠ 1 ∧ ‖b - 1‖ ≤ δ}, ?_, ?_⟩
  · exact mem_map.mpr (mem_of_superset (punctured_closedBall_mem_nhdsNE_one δ hδ) (Set.subset_preimage_image _ _))
  · rintro _ ⟨b, ⟨hb1, hbδ⟩, rfl⟩ _ ⟨b', ⟨hb1', hbδ'⟩, rfl⟩
    have h := cocycleDiffQuotEntry_sub_coeff U (by positivity) b b' (hd b b' hb1 hb1' hbδ hbδ') i j m
    rw [dist_eq_norm]
    have h2 : ‖oneVarMvSeriesCoeff (cocycleDiffQuotEntry U b i j) m - oneVarMvSeriesCoeff (cocycleDiffQuotEntry U b' i j) m‖ ≤ ε / 2 := by
      rwa [← le_div_iff₀ hrm, mul_div_assoc, div_self hrm.ne', mul_one] at h
    linarith

def cocycleDerivLimit (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (i j : Fin R) :
    MvPowerSeries (Fin 1) ℂ_[p] :=
  fun I => limUnder (𝓝[≠] (1 : ℤ_[p])) (fun b => coeff I (cocycleDiffQuotEntry U b i j))

theorem cocycleDerivLimit_tendsto (hc : diffQuotCauchy) (hp3 : 3 ≤ p) {m0 : ℕ}
    {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isGammaModuleCocycle p R m0 U) (i j : Fin R)
    (I : Fin 1 →₀ ℕ) :
    Tendsto (fun b => coeff I (cocycleDiffQuotEntry U b i j)) (𝓝[≠] 1) (𝓝 (coeff I (cocycleDerivLimit U i j))) := by
  obtain ⟨L, hL⟩ := cocycleDiffQuotEntry_lim hc hp3 hG i j (I 0)
  have hL' : Tendsto (fun b => coeff I (cocycleDiffQuotEntry U b i j)) (𝓝[≠] 1) (𝓝 L) := by
    have e := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.finOne_eq_single I
    rw [e]
    exact hL
  exact tendsto_nhds_limUnder ⟨L, hL'⟩

theorem cocycleDerivLimit_bd (hc : diffQuotCauchy) (hp3 : 3 ≤ p) {m0 : ℕ}
    {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isGammaModuleCocycle p R m0 U) :
    ∃ c : ℝ, ∀ (n : ℕ) (i j : Fin R) (m : ℕ),
      ‖oneVarMvSeriesCoeff (cocycleDerivLimit U i j) m‖ * AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ^ m ≤ (p : ℝ) ^ ((n : ℝ) + c) := by
  haveI := AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.padicInt_nhdsNE_one_neBot₂ (p := p)
  obtain ⟨c, hcn⟩ := hc p hp3 R m0 U hG
  refine ⟨c, fun n i j m => ?_⟩
  obtain ⟨δ0, hδ0, hb, -⟩ := hcn n
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht := cocycleDerivLimit_tendsto hc hp3 hG i j (Finsupp.single 0 m)
  have hcont := (ht.norm).mul_const (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ^ m)
  refine le_of_tendsto hcont ?_
  filter_upwards [punctured_closedBall_mem_nhdsNE_one δ0 hδ0] with b hb'
  exact cocycleDiffQuotEntry_coeff_bd U (Real.rpow_pos_of_pos hp0 _).le b (hb b hb'.1 hb'.2) i j m

theorem cocycleDerivLimit_mem (hc : diffQuotCauchy) (hp3 : 3 ≤ p) {m0 : ℕ}
    {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isGammaModuleCocycle p R m0 U) (i j : Fin R)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : cocycleDerivLimit U i j ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  obtain ⟨c, hbd⟩ := cocycleDerivLimit_bd hc hp3 hG
  obtain ⟨n, hn⟩ := ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.tendsto_levelRadius_one p).eventually (lt_mem_nhds hr1)).exists
  have hrn := levelRadius_pos (p := p) n
  rw [mem_tateAlgebraEqualRadius_iff_tendsto]
  have hq0 : 0 ≤ r / AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n := div_nonneg hr0 hrn.le
  have hq1 : r / AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n < 1 := (div_lt_one hrn).mpr hn
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul ((p : ℝ) ^ ((n : ℝ) + c))
  rw [mul_zero] at hlim
  refine squeeze_zero (fun m => by positivity) (fun m => ?_) hlim
  have h := hbd n i j m
  calc ‖oneVarMvSeriesCoeff (cocycleDerivLimit U i j) m‖ * r ^ m
      = (‖oneVarMvSeriesCoeff (cocycleDerivLimit U i j) m‖ * AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ^ m) *
          (r / AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) ^ m := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hrn m).ne']
    _ ≤ (p : ℝ) ^ ((n : ℝ) + c) * (r / AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) ^ m :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hq0 m)

theorem cocycle_deriv_exists_of_cauchy (hc : diffQuotCauchy) : cocycleDerivExists := by
  intro p _ hp3 R m0 U hG
  obtain ⟨c, hbd⟩ := cocycleDerivLimit_bd hc hp3 hG
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun i j => cocycleDerivLimit U i j, fun r hr i j => ?_, fun i j I => ?_, c, 0, fun n _ i j => ?_⟩
  · have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos hp0 _).le.trans hr.1
    exact cocycleDerivLimit_mem hc hp3 hG i j r hr0 hr.2.1
  · exact (cocycleDerivLimit_tendsto hc hp3 hG i j I).congr fun b => cocycleDiffQuotEntry_coeff U b i j I
  · have hmem : cocycleDerivLimit U i j ∈ tateAlgebraEqualRadius ℂ_[p] 1 (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
      cocycleDerivLimit_mem hc hp3 hG i j _ (levelRadius_pos n).le
        (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius_bounds (Fact.out : p.Prime) n).2
    refine ((multFormalGroupFunctions p hp3).levelRestriction_norm n (Nat.zero_le n) _ hmem).trans ?_
    exact discGaussNorm_le_of_forall_coeff _ _ (Real.rpow_pos_of_pos hp0 _).le _ fun m => hbd n i j m

theorem S2n_of (hc : diffQuotCauchy) : diffQuotNormConvergence := by
  intro p _ hp3 R m0 U hG T _ hTs n ε hε
  haveI := AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.padicInt_nhdsNE_one_neBot₂ (p := p)
  obtain ⟨c, hcn⟩ := hc p hp3 R m0 U hG
  obtain ⟨δ0, -, -, hcau⟩ := hcn n
  obtain ⟨δ, hδ, hd⟩ := hcau ε hε
  filter_upwards [punctured_closedBall_mem_nhdsNE_one δ hδ] with a ha i j
  have e : MvPowerSeries.C ((rankOneBaseCp p).ι (a - 1))⁻¹ * (cocycleBaseChangeCp p U a - 1) i j - T i j =
      @HSub.hSub (rankOneBaseCp p).PS (rankOneBaseCp p).PS (rankOneBaseCp p).PS _ (cocycleDiffQuotEntry U a i j) (T i j) := by
    rw [Matrix.sub_apply, cocycleBaseChangeCp_sub_one]
    rfl
  rw [e]
  refine discGaussNorm_le_of_forall_coeff _ ε hε.le _ fun m => ?_
  have hT := (hTs i j (Finsupp.single 0 m)).congr' (Eventually.of_forall fun b =>
    (cocycleDiffQuotEntry_coeff U b i j (Finsupp.single 0 m)).symm)
  have hlim := ((tendsto_const_nhds (x := oneVarMvSeriesCoeff (cocycleDiffQuotEntry U a i j) m)).sub hT).norm.mul_const
    (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ^ m)
  have hval : oneVarMvSeriesCoeff (@HSub.hSub (rankOneBaseCp p).PS (rankOneBaseCp p).PS (rankOneBaseCp p).PS _ (cocycleDiffQuotEntry U a i j) (T i j)) m =
      oneVarMvSeriesCoeff (cocycleDiffQuotEntry U a i j) m - coeff (Finsupp.single 0 m) (T i j) := map_sub (coeff _) _ _
  rw [hval]
  refine le_of_tendsto hlim ?_
  filter_upwards [punctured_closedBall_mem_nhdsNE_one δ hδ] with b hb
  exact cocycleDiffQuotEntry_sub_coeff U hε.le a b (hd a b ha.1 hb.1 ha.2 hb.2) i j m

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
