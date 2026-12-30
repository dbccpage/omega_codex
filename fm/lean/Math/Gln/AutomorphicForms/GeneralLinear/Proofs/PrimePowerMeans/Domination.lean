import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means

open Filter Set
open scoped Classical NNReal ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanDomination
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.PrimePowerMeans

theorem main : DirichletAnalysis.UltrafilterLimitRules → ConvergentSeriesMeanZero := by
  intro hul ι Q f hQ hsum
  set B : ℝ := ∑' p, (f p : ℝ) / Q p
  have hB : ∀ s : ℝ, 1 ≤ s → (∑' p, (f p : ℝ≥0∞) * ENNReal.ofReal (Q p ^ (-s))) ≤ ENNReal.ofReal B := by
    intro s hs
    have hnn : ∀ p, 0 ≤ (f p : ℝ) / Q p := by
      intro p
      have : 0 < Q p := lt_trans zero_lt_one (hQ p)
      positivity
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine ENNReal.tsum_le_tsum fun p => ?_
    have hQp : 0 < Q p := lt_trans zero_lt_one (hQ p)
    have h1 : Q p ^ (-s) ≤ (Q p)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (hQ p).le (by linarith)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 (f p).2
  unfold mean
  refine hul.2.1 _ 0 ?_
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal B) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
        (fun _ => bot_le) fun k => ENNReal.inv_le_inv.mpr le_self_add
    have := ENNReal.Tendsto.mul_const h0 (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    rwa [zero_mul] at this
  have hle : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹ * ∑' p, (f p : ℝ≥0∞) *
        ENNReal.ofReal (Q p ^ (-(1 + 1 / ((k : ℝ) + 1))))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun k => ?_
    gcongr
    exact hB _ (by have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
                   linarith)
  exact hle.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end GeneralLinearForms.Proofs₂.PrimePowerMeanDomination
