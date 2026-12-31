import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaceSplitting.Intertwining

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial Matrix
noncomputable section

open Classical in
theorem spl_main (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) (hG : GradedOrGrowthStatement CC μ0 r) : SplittingProperty CC μ0 r := by
  intro y x l lam ε q P P0 hl0 hll hε hq0 hq1 hεq hCP hP0m hP0c hdeg hclose w hw
  obtain ⟨m, b, U, hli, hspan, hsh, hU, hPU⟩ := hCP
  have hμ0 : 0 ≤ μ0 := (hG y).1
  have hlpos : 0 < ‖l‖ := lt_of_le_of_lt (hμ0.trans hl0) hll
  have hl : l ≠ 0 := norm_pos_iff.mp hlpos
  have hmr : m ≤ r := by
    have := hli.fintype_card_le_finrank
    simpa using this
  have hdm : P0.natDegree = m := by
    rw [← hdeg, hPU, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← hspan] at hw
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun y.Ψ).1 hw
  show spl_Φ b c ∈ _
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    have : spl_Φ b c = 0 := by simp [spl_Φ]
    rw [this]; exact Submodule.zero_mem _
  have hδ : ‖l‖⁻¹ * μ0 ≤ 1 := by
    rw [inv_mul_le_iff₀ hlpos, mul_one]; linarith
  have hb : ∀ v, ‖scaledDerivationAddMulVec y.D l U v‖ ≤ ‖v‖ := norm_scaledDerivationAddMulVec_le y.D l U μ0 hμ0 y.D_le hδ hU
  have hε0 : 0 ≤ ε := le_trans (div_nonneg hμ0 hlpos.le) hε
  have hPT : ∀ v, ‖(aeval (spl_T y.D l U hb) P0) v‖ ≤ ε * ‖v‖ := by
    intro v
    have e1 : (aeval (spl_T y.D l U hb) P0) v = ∑ k ∈ Finset.range (P0.natDegree + 1),
        P0.coeff k • (((spl_T y.D l U hb) ^ k) v - (U ^ k) *ᵥ v) + (aeval U P0) *ᵥ v := by
      rw [spl_aeval_T, spl_aeval_U, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_sub, sub_add_cancel]
    have e2 : aeval U P0 = aeval U (P0.map (algebraMap CC y.Ψ) - P) := by
      rw [map_sub, aeval_map_algebraMap, hPU, Matrix.aeval_self_charpoly, sub_zero]
    rw [e1, e2, spl_aeval_U]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hε0 (norm_nonneg _))
        fun k _ => ?_
      rw [norm_smul]
      refine (mul_le_mul (hP0c k) (spl_pow_diff y.D l U μ0 hμ0 y.D_le hU hb k v) (norm_nonneg _)
        zero_le_one).trans ?_
      rw [one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rwa [← div_eq_inv_mul]
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hε0 (norm_nonneg _))
        fun k _ => ?_
      rw [norm_smul]
      refine mul_le_mul ?_ (spl_pow_mulVec_le U hU k v) (norm_nonneg _) hε0
      rw [coeff_sub, coeff_map, norm_sub_rev]
      exact hclose k
  have hqr : q ^ r < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  obtain ⟨c0, hc0l, hc0u⟩ := AbsoluteGrothendieck.exists_norm_btwn_of_isAlgClosed (K := CC) hε0 hεq
  have hc0pos : 0 < ‖c0‖ := hε0.trans_lt hc0l
  have hc0 : c0 ≠ 0 := norm_pos_iff.mp hc0pos
  have hcomm : spl_T y.D l U hb * aeval (spl_T y.D l U hb) P0 =
      aeval (spl_T y.D l U hb) P0 * spl_T y.D l U hb := by
    have h1 : aeval (spl_T y.D l U hb) (X * P0) = spl_T y.D l U hb * aeval (spl_T y.D l U hb) P0 := by
      rw [map_mul, aeval_X]
    have h2 : aeval (spl_T y.D l U hb) (P0 * X) = aeval (spl_T y.D l U hb) P0 * spl_T y.D l U hb := by
      rw [map_mul, aeval_X]
    rw [← h1, ← h2, mul_comm]
  have hyp : AbsoluteGrothendieck.approxPolynomialRelation (spl_T y.D l U hb) (c0⁻¹ • aeval (spl_T y.D l U hb) P0) P0 c0 := by
    refine ⟨spl_T_norm _ _ _ hb, ?_, ?_, hP0m, ?_, hc0u.trans hqr, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [ContinuousLinearMap.smul_apply, norm_smul, norm_inv, one_mul, inv_mul_le_iff₀ hc0pos]
      exact (hPT v).trans (mul_le_mul_of_nonneg_right hc0l.le (norm_nonneg _))
    · rw [mul_smul_comm, smul_mul_assoc, hcomm]
    · intro a ha
      exact spl_root_le P0 hP0m hP0c a (isRoot_of_mem_roots ha)
    · rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hrad : AbsoluteGrothendieck.normRootRadius c0 P0.natDegree ≤ q := by
    unfold AbsoluteGrothendieck.normRootRadius
    rw [hdm, one_div]
    calc ‖c0‖ ^ ((m : ℝ)⁻¹) ≤ (q ^ m) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) (hc0u.le.trans (pow_le_pow_of_le_one hq0.le hq1.le hmr))
            (by positivity)
      _ = q := Real.pow_rpow_inv_natCast hq0.le (by omega)
  have hrad0 : 0 ≤ AbsoluteGrothendieck.normRootRadius c0 P0.natDegree := Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨R, hR⟩ := AbsoluteGrothendieck.main_reps CC P0 _ hrad0
  have hsplit := (AbsoluteGrothendieck.rootClusterSplitting_holds CC (Fin m → y.Ψ) _ _ P0 c0 hyp R hR).1
  have hcmem : c ∈ ⨆ i : R, AbsoluteGrothendieck.limsupGrowthLeSubspace (spl_T y.D l U hb) (i : CC) (AbsoluteGrothendieck.normRootRadius c0 P0.natDegree) := by
    rw [hsplit.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => spl_Φ b v ∈ _) hcmem ?_ ?_ ?_
  · intro i v hv
    refine Submodule.subset_span (Set.mem_iUnion₂.2 ⟨(i : CC), isRoot_of_mem_roots (hR.1 _ i.2), ?_⟩)
    exact spl_slow_gr y x l hl b U hsh hb (i : CC) _ q hrad v hv
  · rw [spl_Φ_zero]; exact Submodule.zero_mem _
  · intro v v' hv hv'
    rw [spl_Φ_add]; exact Submodule.add_mem _ hv hv'

end
end AbsoluteGrothendieck.DifferentialModuleFamily
