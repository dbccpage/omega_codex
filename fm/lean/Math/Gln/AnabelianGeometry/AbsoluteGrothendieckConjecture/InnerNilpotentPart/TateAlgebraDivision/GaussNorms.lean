import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DivisionBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.FourierInversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {h k : ℕ}

theorem nonneg_of_gaussNormLe {f : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (hf : HasTateGaussNormLe p k f B) : 0 ≤ B :=
  (polyradiusGaussNorm_nonneg _ _).trans hf.2
theorem gaussNormLe_mono {f : MvPowerSeries (Fin h) ℂ_[p]} {B B' : ℝ} (hf : HasTateGaussNormLe p k f B) (hB : B ≤ B') : HasTateGaussNormLe p k f B' :=
  ⟨hf.1, hf.2.trans hB⟩
theorem gaussNormLe_add {f g : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (hf : HasTateGaussNormLe p k f B) (hg : HasTateGaussNormLe p k g B) :
    HasTateGaussNormLe p k (f + g) B :=
  ⟨add_mem hf.1 hg.1, (polyradiusGaussNorm_add_le_max (fun _ => rho_radius_pos p k) hf.1 hg.1).trans (max_le hf.2 hg.2)⟩
theorem gaussNormLe_mul {f g : MvPowerSeries (Fin h) ℂ_[p]} {B B' : ℝ} (hf : HasTateGaussNormLe p k f B) (hg : HasTateGaussNormLe p k g B') :
    HasTateGaussNormLe p k (f * g) (B * B') :=
  ⟨mul_mem hf.1 hg.1, (polyradiusGaussNorm_mul (fun _ => rho_radius_pos p k) hf.1 hg.1).trans_le
    (mul_le_mul hf.2 hg.2 (polyradiusGaussNorm_nonneg _ _) (nonneg_of_gaussNormLe p hf))⟩
theorem gaussNormLe_C (a : ℂ_[p]) : HasTateGaussNormLe p k (MvPowerSeries.C a : MvPowerSeries (Fin h) ℂ_[p]) ‖a‖ :=
  ⟨MvPowerSeries.isRestricted_C _ a, (polyradiusGaussNorm_C _ a).le⟩
theorem gaussNormLe_one : HasTateGaussNormLe p k (1 : MvPowerSeries (Fin h) ℂ_[p]) 1 := by
  simpa using gaussNormLe_C p (h := h) (k := k) 1
theorem gaussNormLe_zero {B : ℝ} (hB : 0 ≤ B) : HasTateGaussNormLe p k (0 : MvPowerSeries (Fin h) ℂ_[p]) B :=
  gaussNormLe_mono p (by simpa using gaussNormLe_C p (h := h) (k := k) 0) hB
theorem gaussNormLe_X (i : Fin h) : HasTateGaussNormLe p k (MvPowerSeries.X i : MvPowerSeries (Fin h) ℂ_[p]) (torsionPointRadius p k) :=
  ⟨tate_X p _ i, (polyradiusGaussNorm_X (fun _ => rho_radius_pos p k) i).le⟩
theorem gaussNormLe_pow {f : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (hf : HasTateGaussNormLe p k f B) (n : ℕ) : HasTateGaussNormLe p k (f ^ n) (B ^ n) := by
  induction n with
  | zero => simpa using gaussNormLe_one p
  | succ n ih => rw [pow_succ, pow_succ]; exact gaussNormLe_mul p ih hf
theorem gaussNormLe_sum {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, HasTateGaussNormLe p k (f i) B) : HasTateGaussNormLe p k (∑ i ∈ s, f i) B :=
  sum_mem_and_polyradiusGaussNorm_sum_le p (rho_radius_pos p k) s f hB hf
theorem gaussNormLe_aeval_X (i : Fin h) (Q : Polynomial ℂ_[p]) {B : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ l, ‖Q.coeff l‖ * torsionPointRadius p k ^ l ≤ B) :
    HasTateGaussNormLe p k (Polynomial.aeval (MvPowerSeries.X i : MvPowerSeries (Fin h) ℂ_[p]) Q) B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine gaussNormLe_sum p _ hB fun l _ => ?_
  rw [MvPowerSeries.smul_eq_C_mul]
  exact gaussNormLe_mono p (gaussNormLe_mul p (gaussNormLe_C p _) (gaussNormLe_pow p (gaussNormLe_X p i) l)) (hQ l)
theorem norm_coeff_mul_radius_pow_le_of_nm {f : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (hf : HasTateGaussNormLe p k f B) (M : Fin h →₀ ℕ) :
    ‖MvPowerSeries.coeff M f‖ * ∏ m, torsionPointRadius p k ^ M m ≤ B := (norm_coeff_mul_prod_le_gaussNorm p hf.1 M).trans hf.2

def coeffwiseTsum₃ {ι : Type} (u : ι → MvPowerSeries (Fin h) ℂ_[p]) : MvPowerSeries (Fin h) ℂ_[p] :=
  fun L => ∑' t, MvPowerSeries.coeff L (u t)
theorem coeff_seriesSum {ι : Type} (u : ι → MvPowerSeries (Fin h) ℂ_[p]) (L : Fin h →₀ ℕ) :
    MvPowerSeries.coeff L (coeffwiseTsum₃ p u) = ∑' t, MvPowerSeries.coeff L (u t) := rfl

theorem summable_of_norm_mul_le_of_tendsto_cofinite {ι : Type} {v : ι → ℂ_[p]} {b : ι → ℝ} {c : ℝ} (hc : 0 < c) (hv : ∀ t, ‖v t‖ * c ≤ b t)
    (hb : Tendsto b cofinite (𝓝 0)) : Summable v := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => (le_div_iff₀ hc).2 (hv t)) ?_
  simpa using hb.div_const c

theorem nm_seriesSum {ι : Type} {u : ι → MvPowerSeries (Fin h) ℂ_[p]} {b : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ t, HasTateGaussNormLe p k (u t) (b t)) (hb : Tendsto b cofinite (𝓝 0)) (hbB : ∀ t, b t ≤ B) :
    HasTateGaussNormLe p k (coeffwiseTsum₃ p u) B := by
  have hρ := rho_radius_pos p k
  have key : ∀ (L : Fin h →₀ ℕ) (ε : ℝ), 0 ≤ ε →
      (∀ t, ‖MvPowerSeries.coeff L (u t)‖ * ∏ m, torsionPointRadius p k ^ L m ≤ ε) →
      ‖MvPowerSeries.coeff L (coeffwiseTsum₃ p u)‖ * ∏ m, torsionPointRadius p k ^ L m ≤ ε := by
    intro L ε hε ht
    have hc : 0 < ∏ m, torsionPointRadius p k ^ L m := by positivity
    rw [coeff_seriesSum, ← le_div_iff₀ hc]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
      fun t => (le_div_iff₀ hc).2 (ht t)
  refine ⟨?_, polyradiusGaussNorm_le_of_forall_le hB fun L => ?_⟩
  · show MvPowerSeries.IsRestricted _ _
    unfold MvPowerSeries.IsRestricted
    simp only [finsupp_prod_const_pow_eq_prod]
    rw [(Metric.nhds_basis_closedBall (x := (0 : ℝ))).tendsto_right_iff]
    intro ε hε
    have h1 : {t | ¬ b t < ε}.Finite := hb.eventually (gt_mem_nhds hε)
    have h2 : ∀ᶠ L in cofinite, ∀ t ∈ {t | ¬ b t < ε},
        ‖MvPowerSeries.coeff L (u t)‖ * ∏ m, torsionPointRadius p k ^ (L : Fin h →₀ ℕ) m < ε :=
      (eventually_all_finite h1).2 fun t _ => (wt_tendsto p (hu t).1).eventually (gt_mem_nhds hε)
    refine h2.mono fun L hL => ?_
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)]
    refine key L ε hε.le fun t => ?_
    by_cases ht : b t < ε
    · exact (norm_coeff_mul_radius_pow_le_of_nm p (hu t) L).trans ht.le
    · exact (hL t ht).le
  · rw [finsupp_prod_const_pow_eq_prod]
    exact key L B hB fun t => (norm_coeff_mul_radius_pow_le_of_nm p (hu t) L).trans (hbB t)

theorem hasSum_coeff_mul_seriesSum {ι : Type} {u : ι → MvPowerSeries (Fin h) ℂ_[p]}
    (hs : ∀ L, Summable fun t => MvPowerSeries.coeff L (u t)) (w : MvPowerSeries (Fin h) ℂ_[p])
    (L : Fin h →₀ ℕ) :
    HasSum (fun t => MvPowerSeries.coeff L (w * u t)) (MvPowerSeries.coeff L (w * coeffwiseTsum₃ p u)) := by
  classical
  simp only [MvPowerSeries.coeff_mul, coeff_seriesSum]
  exact hasSum_sum fun q _ => (hs q.2).hasSum.mul_left _

end
end AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
