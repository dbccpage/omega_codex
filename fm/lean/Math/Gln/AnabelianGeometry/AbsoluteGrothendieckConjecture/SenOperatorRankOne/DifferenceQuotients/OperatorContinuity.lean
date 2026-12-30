import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.SubstitutionEstimate

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem cocycleOperator_sub_one_apply (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (c : ℤ_[p])
    (v : cpSeriesVector p R) :
    (cocycleOperator p U c - 1) v = (cocycleMatrixCp U c - 1).mulVec (fun i => binomialSubstCp c (v i)) +
      ((fun i => binomialSubstCp c (v i)) - v) := by
  rw [LinearMap.sub_apply, Module.End.one_apply, cocycleOperator_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  abel

theorem cocycleMatrixCp_sub_one (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (c : ℤ_[p])
    (i j : Fin R) :
    (cocycleMatrixCp U c - 1) i j =
      MvPowerSeries.map (rankOneBaseCp p).ι (U c i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j) := by
  rw [Matrix.sub_apply, map_sub, cocycleMatrixCp, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem binomialSubstCp_sub (c : ℤ_[p]) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (f : MvPowerSeries (Fin 1) ℂ_[p]) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (binomialSubstCp c f - f) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBaseCp p).ι c - 1 - X 0) / r *
        polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
  AbsoluteGrothendieck.SenOperatorRankOne.A.gaussNorm_subst_sub_self_le r hr0 hr1 _ (constantCoeff_binomial_sub_one c) (norm_coeff_binomial_sub_one_le c) f hf

theorem hasOperatorNormLe_op_sub (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (c : ℤ_[p]) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (B1 B2 : ℝ) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (h1 : ∀ i j, polyradiusGaussNorm (fun _ : Fin 1 => r) ((cocycleMatrixCp U c - 1) i j) ≤ B1)
    (h2 : polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBaseCp p).ι c - 1 - X 0) ≤ B2 * r) :
    hasOperatorNormLe p r (max B1 B2) (cocycleOperator p U c - 1) := fun v hv => by
  have hs : ∀ i, binomialSubstCp c (v i) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    fun i => (binomialSubstCp_mem c r hr0.le hr1 (v i) (hv i)).1
  have hQ : ∀ i j, (cocycleMatrixCp U c - 1) i j ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := fun i j => by
    rw [Matrix.sub_apply]
    refine Subring.sub_mem _ (cocycleMatrixCp_mem U c r hr0.le hr1 i j).1 ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  obtain ⟨m1, n1⟩ := vectorGaussNorm_mulVec_le₂ r hr0.le (cocycleMatrixCp U c - 1) B1 hB1 hQ h1 _ hs
  have hd : ∀ i, ((fun i => binomialSubstCp c (v i)) - v) i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    fun i => Subring.sub_mem _ (hs i) (hv i)
  have n2 : vectorGaussNorm r ((fun i => binomialSubstCp c (v i)) - v) ≤ B2 * vectorGaussNorm r v := by
    refine vectorGaussNorm_le_of_forall_le r _ (mul_nonneg hB2 (vectorGaussNorm_nonneg r v)) _ fun i => ?_
    show polyradiusGaussNorm _ (binomialSubstCp c (v i) - v i) ≤ _
    refine (binomialSubstCp_sub c r hr0 hr1 (v i) (hv i)).trans ?_
    have hg : polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBaseCp p).ι c - 1 - X 0) / r ≤ B2 := by
      rw [div_le_iff₀ hr0]; exact h2
    exact mul_le_mul hg (polyradiusGaussNorm_le_vectorGaussNorm r v i) (discGaussNorm_nonneg r _) hB2
  have hn1 : vectorGaussNorm r (fun i => binomialSubstCp c (v i)) ≤ vectorGaussNorm r v :=
    vectorGaussNorm_le_of_forall_le r _ (vectorGaussNorm_nonneg r v) _ fun i =>
      (binomialSubstCp_mem c r hr0.le hr1 (v i) (hv i)).2.trans (polyradiusGaussNorm_le_vectorGaussNorm r v i)
  rw [cocycleOperator_sub_one_apply]
  refine ⟨fun i => Subring.add_mem _ (m1 i) (hd i), ?_⟩
  refine (vectorGaussNorm_add_le_max r hr0.le _ _ m1 hd).trans ?_
  rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg r v)]
  refine max_le_max (n1.trans ?_) n2
  exact mul_le_mul_of_nonneg_left hn1 hB1

theorem gauss_binX (c : ℤ_[p]) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBaseCp p).ι c - 1 - X 0) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBaseCp p).ι (c - 1) - 1) := by
  have e : (padicBinomialSeries₂ (rankOneBaseCp p).ι c - 1 - X 0 : MvPowerSeries (Fin 1) ℂ_[p]) =
      padicBinomialSeries₂ (rankOneBaseCp p).ι 1 * (padicBinomialSeries₂ (rankOneBaseCp p).ι (c - 1) - 1) := by
    rw [mul_sub, mul_one, ← padicBinomialSeries_add, add_sub_cancel, binomialSeries_one_eq_one_add_X]
    ring
  rw [e]
  refine (discGaussNorm_mul_le r hr0 _ _ (binomialSeries_mem_tateAlgebra _ norm_rankOneBaseCp_coe_le_one 1 r hr0 hr1)
    (binomialSeries_sub_one_mem_tateAlgebra _ norm_rankOneBaseCp_coe_le_one _ r hr0 hr1)).trans ?_
  rw [gauss_bin _ norm_rankOneBaseCp_coe_le_one 1 r hr0 hr1, one_mul]

theorem gam_of_norm' {m : ℕ} {a : ℤ_[p]} (h : ‖a - 1‖ ≤ ((p : ℝ) ^ m)⁻¹) :
    isOneModPow p m a := by
  have h' : ‖a - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by rwa [zpow_neg, zpow_natCast]
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at h'
  exact h'

theorem cocycleOperatorTendstoOne_holds : cocycleOperatorTendstoOne := by
  intro p _ R m0 U hG r hr0 hr1 ε hε
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr1
  obtain ⟨N, hN⟩ := hG.2.2.2.1 k
  have hsmall := bin_small (rankOneBaseCp p).ι norm_rankOneBaseCp_coe_le_one (rankOneBaseCp p).ι_cont r hr.le hr1
    (ε * r) (mul_pos hε hr)
  have htend : Tendsto (fun c : ℤ_[p] => c - 1) (𝓝 1) (𝓝 0) := by
    have h := (continuous_sub_right (1 : ℤ_[p])).tendsto (1 : ℤ_[p])
    rwa [sub_self] at h
  have hball : ∀ᶠ c in 𝓝 (1 : ℤ_[p]), dist c 1 < ((p : ℝ) ^ N)⁻¹ :=
    Metric.ball_mem_nhds 1 (by positivity)
  filter_upwards [htend.eventually hsmall, hball] with c hc1 hc2 hcG
  have hcN : isOneModPow p N c := by
    refine AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.gam_of_norm' ?_
    rw [dist_eq_norm] at hc2; exact hc2.le
  have hmm := hN c hcG hcN
  refine hasOperatorNormLe_mono (hasOperatorNormLe_op_sub U c r hr hr1 (r ^ k) ε (by positivity) hε.le
    (fun i j => ?_) ?_) (max_le hk.le le_rfl)
  · rw [cocycleMatrixCp_sub_one]
    refine (AbsoluteGrothendieck.SenOperatorRankOne.A.gaussNorm_le_max_pow_of_mem_maxIdeal_pow p (hmm i j) hr.le hr1.le).trans (le_of_eq ?_)
    rw [max_eq_left hr0]
  · exact (gauss_binX c r hr.le hr1).trans hc1

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
