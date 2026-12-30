import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.PowerSeriesEvaluation

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Stmt
  Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Sub

variable {r : ℝ}

theorem mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₂ (hr0 : 0 ≤ r) (hr1 : r < 1) (g : MvPowerSeries (Fin 1) ℂ_[p])
    (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) : g ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  rw [mem_tateAlgebraEqualRadius_iff_tendsto]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  calc ‖oneVarMvSeriesCoeff g n‖ * r ^ n ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right (hg1 n) (by positivity)
    _ = r ^ n := one_mul _

theorem ev_g_le (hr0 : 0 ≤ r) (hr1 : r < 1) (g : MvPowerSeries (Fin 1) ℂ_[p])
    (hg0 : constantCoeff g = 0) (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) {x : ℂ_[p]} (hx : ‖x‖ ≤ r) :
    ‖seriesEvalCp x g‖ ≤ ‖x‖ := by
  have hs := (summable_coeff_mul_pow_of_mem_tateAlgebra hx (mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₂ hr0 hr1 g hg1)).hasSum.tendsto_sum_nat
  refine le_of_tendsto hs.norm (Eventually.of_forall fun N => ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hg0, zero_mul, norm_zero]
    exact norm_nonneg x
  · rw [norm_mul, norm_pow]
    have hx1 : ‖x‖ ≤ 1 := hx.trans hr1.le
    calc ‖coeff (Finsupp.single 0 k) g‖ * ‖x‖ ^ k ≤ 1 * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (hg1 k) (by positivity)
      _ = ‖x‖ ^ k := one_mul _
      _ ≤ ‖x‖ := pow_le_of_le_one (norm_nonneg x) hx1 hk.ne'

theorem subst_poly (g : MvPowerSeries (Fin 1) ℂ_[p]) (hg0 : constantCoeff g = 0) (N : ℕ)
    (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    subst (fun _ : Fin 1 => g) (seriesTruncInVariable 0 N f) =
      ∑ k ∈ Finset.range N, C (coeff (Finsupp.single 0 k) f) * g ^ k := by
  have ha : HasSubst (fun _ : Fin 1 => g) := hasSubst_of_constantCoeff_zero fun _ => hg0
  unfold seriesTruncInVariable
  rw [← coe_substAlgHom ha, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, coe_substAlgHom, subst_X ha]
  congr 1
  have := (substAlgHom ha).commutes (coeff (Finsupp.single 0 k) f)
  rw [coe_substAlgHom] at this
  exact this

theorem seriesEvalCp_subst (hr0 : 0 ≤ r) (hr1 : r < 1) (g : MvPowerSeries (Fin 1) ℂ_[p])
    (hg0 : constantCoeff g = 0) (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) {x : ℂ_[p]} (hx : ‖x‖ ≤ r)
    {f : MvPowerSeries (Fin 1) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp x (subst (fun _ : Fin 1 => g) f) = seriesEvalCp (seriesEvalCp x g) f := by
  have ha : HasSubst (fun _ : Fin 1 => g) := hasSubst_of_constantCoeff_zero fun _ => hg0
  have hgm := mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₂ hr0 hr1 g hg1
  have hy : ‖seriesEvalCp x g‖ ≤ r := (ev_g_le hr0 hr1 g hg0 hg1 hx).trans hx
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_gaussNorm_sub_seriesTruncInVariable_le 0 hf hε
  have htr : seriesTruncInVariable 0 N f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := seriesTruncInVariable_mem 0 N f r
  have hd : f - seriesTruncInVariable 0 N f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := sub_mem hf htr
  have hs := fun h (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) => subst_integral_mem_tateAlgebra_and_gaussNorm_le r hr0 hr1 g hg0 hg1 h hh
  have hsplit : subst (fun _ : Fin 1 => g) f = subst (fun _ : Fin 1 => g) (f - seriesTruncInVariable 0 N f) +
      subst (fun _ : Fin 1 => g) (seriesTruncInVariable 0 N f) := by
    rw [← coe_substAlgHom ha, ← map_add, sub_add_cancel]
  have hpoly : seriesEvalCp x (subst (fun _ : Fin 1 => g) (seriesTruncInVariable 0 N f)) =
      seriesEvalCp (seriesEvalCp x g) (seriesTruncInVariable 0 N f) := by
    rw [subst_poly g hg0 N f, seriesEvalCp_sum hx _ _ fun k _ =>
      Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₈ r _) (Subring.pow_mem _ hgm k)]
    show _ = seriesEvalInVariable 0 (seriesEvalCp x g) (seriesTruncInVariable 0 N f)
    rw [seriesEvalInVariable_tr]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [seriesEvalCp_C_mul, seriesEvalCp_pow hx hgm]
  have e1 : seriesEvalCp x (subst (fun _ : Fin 1 => g) f) =
      seriesEvalCp x (subst (fun _ : Fin 1 => g) (f - seriesTruncInVariable 0 N f)) +
        seriesEvalCp x (subst (fun _ : Fin 1 => g) (seriesTruncInVariable 0 N f)) := by
    rw [hsplit, seriesEvalCp_add hx (hs _ hd).1 (hs _ htr).1]
  have e2 : seriesEvalCp (seriesEvalCp x g) f =
      seriesEvalCp (seriesEvalCp x g) (f - seriesTruncInVariable 0 N f) +
        seriesEvalCp (seriesEvalCp x g) (seriesTruncInVariable 0 N f) := by
    rw [← seriesEvalCp_add hy hd htr, sub_add_cancel]
  rw [e1, e2, hpoly, add_sub_add_right_eq_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_seriesEvalCp_le_polyradiusGaussNorm hx (hs _ hd).1).trans ((hs _ hd).2.trans hN)
  · rw [norm_neg]; exact (norm_seriesEvalCp_le_polyradiusGaussNorm hy hd).trans hN

theorem ev_bin (hr0 : 0 ≤ r) (hr1 : r < 1) {ζ : ℂ_[p]} {n : ℕ} (hζ : ζ ^ (p ^ n) = 1)
    (hx : ‖ζ - 1‖ ≤ r) {a : ℤ_[p]} (ha : isOneModPow p n a) :
    seriesEvalCp (ζ - 1) (padicBinomialSeries₂ (rankOneBaseCp p).ι a) = ζ := by
  obtain ⟨b, hb⟩ := ha
  have hιle := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one (p := p)
  have ha' : a = 1 + b * (p : ℤ_[p]) ^ n := by linear_combination hb
  have hpn : ((p : ℤ_[p]) ^ n) = ((p ^ n : ℕ) : ℤ_[p]) := by push_cast; ring
  have hcomp := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.subst_padicBinomialSeries (rankOneBaseCp p).ι b ((p : ℤ_[p]) ^ n)
  have hmem1 : (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r)
  have hmemb : ∀ c : ℤ_[p], padicBinomialSeries₂ (rankOneBaseCp p).ι c ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := fun c =>
    binomialSeries_mem_tateAlgebra _ hιle c r hr0 hr1
  rw [ha', padicBinomialSeries_add, binomialSeries_one_eq_one_add_X, seriesEvalCp_mul hx hmem1 (hmemb _), ← hcomp,
    seriesEvalCp_subst hr0 hr1 _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.constantCoeff_binomial_sub_one _) (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_coeff_binomial_sub_one_le _) hx (hmemb b)]
  have hG : seriesEvalCp (ζ - 1) (padicBinomialSeries₂ (rankOneBaseCp p).ι ((p : ℤ_[p]) ^ n) - 1) = 0 := by
    rw [seriesEvalCp_sub hx (hmemb _) (one_mem _), seriesEvalCp_one, hpn, padicBinomialSeries_natCast,
      seriesEvalCp_pow hx hmem1, seriesEvalCp_add hx (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r), seriesEvalCp_one, seriesEvalCp_X,
      add_sub_cancel, hζ, sub_self]
  rw [hG, seriesEvalCp_zero_eq_constantCoeff, constantCoeff_padicBinomialSeries, mul_one, seriesEvalCp_add hx (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r),
    seriesEvalCp_one, seriesEvalCp_X, add_sub_cancel]

end Sub

end

end AbsoluteGrothendieck.SenDataFromTilt.J
