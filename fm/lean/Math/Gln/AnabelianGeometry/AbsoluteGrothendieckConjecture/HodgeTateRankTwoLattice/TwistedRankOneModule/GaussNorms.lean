import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.TwistedRankOneModule.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.ActionIsometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.ActionContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ExponentialIndependence.FactorialNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ExponentialIndependence.RadiusOfConvergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.DerivationBound

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def logSeriesGaussNorm (p : ℕ) [Fact p.Prime] (r : ℝ) : ℝ :=
  polyradiusGaussNorm (fun _ : Fin 1 => r) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])

theorem logSeriesGaussNorm_nn (r : ℝ) : 0 ≤ logSeriesGaussNorm p r := discGaussNorm_nonneg r _

theorem mulFormalLog_pow_mem_tateAlgebra {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  Subring.pow_mem _ (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.lb_log_mem hr0 hr1) j

theorem gaussNorm_mulFormalLog_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j) ≤
      logSeriesGaussNorm p r ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one (C : ℂ_[p] →+* MvPowerSeries (Fin 1) ℂ_[p])]
    exact (gauss_C_le r 1).trans (by rw [norm_one])
  | succ j ih =>
    rw [pow_succ, pow_succ]
    refine (discGaussNorm_mul_le r hr0 _ _ (mulFormalLog_pow_mem_tateAlgebra hr0 hr1 j)
      (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.lb_log_mem hr0 hr1)).trans ?_
    exact mul_le_mul_of_nonneg_right ih (logSeriesGaussNorm_nn r)

theorem norm_coeff_mulFormalLog_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j n : ℕ) :
    ‖coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j)‖ * r ^ n ≤
      logSeriesGaussNorm p r ^ j :=
  (norm_oneVarCoeff_mul_pow_le_gaussNorm r _ (mulFormalLog_pow_mem_tateAlgebra hr0 hr1 j) n).trans (gaussNorm_mulFormalLog_pow_le hr0 hr1 j)

theorem expConvergenceRadius_pos : 0 < expConvergenceRadius p := AbsoluteGrothendieck.LeafBundles.ClassDecomposition.expConvergenceRadius_pos_of_prime (Fact.out : p.Prime)

theorem expConvergenceRadius_le_one : expConvergenceRadius p ≤ 1 :=
  (AbsoluteGrothendieck.LeafBundles.ClassDecomposition.expConvergenceRadius_lt_one₃ (Fact.out : p.Prime)).le

theorem norm_inv_factorial_le (j : ℕ) : ‖(((j.factorial : ℕ) : ℂ_[p]))⁻¹‖ ≤ (expConvergenceRadius p)⁻¹ ^ j := by
  have h1 := AbsoluteGrothendieck.LeafBundles.ClassDecomposition.fact_ge (K := ℂ_[p]) (Fact.out : p.Prime)
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄ j
  have h2 : expConvergenceRadius p ^ j ≤ expConvergenceRadius p ^ (j - 1) :=
    pow_le_pow_of_le_one expConvergenceRadius_pos.le expConvergenceRadius_le_one (Nat.sub_le j 1)
  have h3 : 0 < expConvergenceRadius p ^ j := pow_pos expConvergenceRadius_pos j
  rw [norm_inv, inv_pow]
  exact inv_anti₀ h3 (h2.trans h1)

theorem norm_expMulLog_term_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (μ : ℂ_[p]) (j n : ℕ) :
    ‖μ ^ j * (((j.factorial : ℕ) : ℂ_[p]))⁻¹ *
        coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j)‖ * r ^ n ≤
      (‖μ‖ * (expConvergenceRadius p)⁻¹ * logSeriesGaussNorm p r) ^ j := by
  have hom : 0 ≤ (expConvergenceRadius p)⁻¹ := inv_nonneg.2 expConvergenceRadius_pos.le
  rw [norm_mul, norm_mul, norm_pow, mul_pow, mul_pow]
  calc ‖μ‖ ^ j * ‖(((j.factorial : ℕ) : ℂ_[p]))⁻¹‖ *
        ‖coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j)‖ * r ^ n
      = ‖μ‖ ^ j * ‖(((j.factorial : ℕ) : ℂ_[p]))⁻¹‖ *
        (‖coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j)‖ * r ^ n) := by ring
    _ ≤ ‖μ‖ ^ j * (expConvergenceRadius p)⁻¹ ^ j * logSeriesGaussNorm p r ^ j :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_inv_factorial_le j) (pow_nonneg (norm_nonneg _) _))
          (norm_coeff_mulFormalLog_pow_le hr0 hr1 j n) (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hom _))

theorem expMulLogSeries_mem {r r' : ℝ} (hr0 : 0 ≤ r) (hrr : r < r') (hr1 : r' < 1) (μ : ℂ_[p])
    (hμ : ‖μ‖ * (expConvergenceRadius p)⁻¹ * logSeriesGaussNorm p r' ≤ 1) : expMulLogSeries μ ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr
  rw [mem_tateAlgebraEqualRadius_iff_tendsto]
  have hbd : ∀ n : ℕ, ‖oneVarMvSeriesCoeff (expMulLogSeries μ) n‖ * r ^ n ≤ (r / r') ^ n := by
    intro n
    have hpos : 0 < r' ^ n := pow_pos hr'0 n
    have hc : ‖oneVarMvSeriesCoeff (expMulLogSeries μ) n‖ ≤ (r' ^ n)⁻¹ := by
      show ‖coeff (single 0 n) (expMulLogSeries μ)‖ ≤ _
      rw [expMulLogSeries_coeff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (inv_nonneg.2 hpos.le)
        fun j _ => ?_
      rw [show (r' ^ n)⁻¹ = 1 / r' ^ n from (one_div _).symm, le_div_iff₀ hpos]
      exact (norm_expMulLog_term_le hr'0.le hr1 μ j n).trans
        (pow_le_one₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 expConvergenceRadius_pos.le))
          (logSeriesGaussNorm_nn r')) hμ)
    calc ‖oneVarMvSeriesCoeff (expMulLogSeries μ) n‖ * r ^ n ≤ (r' ^ n)⁻¹ * r ^ n :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 n)
      _ = (r / r') ^ n := by rw [div_pow]; field_simp
  refine squeeze_zero (fun n => by positivity) hbd ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hr'0.le) ((div_lt_one hr'0).2 hrr)

theorem coeff_expMulLog_difference_quotient (t x : ℂ_[p]) (ht : t ≠ 0) (n : ℕ) :
    coeff (single 0 n) (C t⁻¹ * (expMulLogSeries (t * x) - 1) - C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) =
      ∑ j ∈ Finset.range (n + 1), (if 2 ≤ j then t ^ (j - 1) * x ^ j *
        (((j.factorial : ℕ) : ℂ_[p]))⁻¹ *
          coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j) else 0) := by
  rw [map_sub, coeff_C_mul, coeff_C_mul, map_sub, expMulLogSeries_coeff]
  rcases n with _ | m
  · have hl0 : coeff (single 0 0) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) = 0 := by
      rw [single_zero, coeff_zero_eq_constantCoeff_apply, mulFormalLog_const]
    rw [Finset.sum_range_one, Finset.sum_range_one, if_neg (by omega), hl0]
    simp
  · have e0 : ∀ f : ℕ → ℂ_[p], ∑ j ∈ Finset.range (m + 1 + 1), f j =
        ∑ i ∈ Finset.range m, f (i + 2) + f 1 + f 0 := fun f => by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
    rw [e0, e0, if_neg (by omega), if_neg (by omega), add_zero, add_zero,
      Finset.sum_congr rfl fun i _ => if_pos (show 2 ≤ i + 2 by omega)]
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      mul_one, one_mul, add_sub_cancel_right]
    rw [mul_add, Finset.mul_sum]
    have h1 : t⁻¹ * (t * x * coeff (single 0 (m + 1)) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) =
        x * coeff (single 0 (m + 1)) (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) := by
      field_simp
    rw [h1, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show i + 2 - 1 = i + 1 by omega, mul_pow]
    field_simp
    ring

theorem gaussNorm_expMulLog_difference_quotient_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t x : ℂ_[p]) (ht : t ≠ 0)
    (htA : ‖t‖ * (‖x‖ * (expConvergenceRadius p)⁻¹ * logSeriesGaussNorm p r) ≤ 1) :
    polyradiusGaussNorm (fun _ : Fin 1 => r)
        (C t⁻¹ * (expMulLogSeries (t * x) - 1) - C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) ≤
      ‖t‖ * (‖x‖ * (expConvergenceRadius p)⁻¹ * logSeriesGaussNorm p r) ^ 2 := by
  set A := ‖x‖ * (expConvergenceRadius p)⁻¹ * logSeriesGaussNorm p r with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 expConvergenceRadius_pos.le))
    (logSeriesGaussNorm_nn r)
  have hC0 : 0 ≤ ‖t‖ * A ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  refine discGaussNorm_le_of_forall_coeff r _ hC0 _ fun n => ?_
  have hpos : 0 < r ^ n := pow_pos hr0 n
  rw [← le_div_iff₀ hpos]
  show ‖coeff (single 0 n) _‖ ≤ _
  rw [coeff_expMulLog_difference_quotient t x ht n]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hC0 hpos.le)
    fun j _ => ?_
  split_ifs with hj
  · rw [le_div_iff₀ hpos]
    have hterm := norm_expMulLog_term_le hr0.le hr1 x j n
    have e1 : t ^ (j - 1) * x ^ j * (((j.factorial : ℕ) : ℂ_[p]))⁻¹ *
        coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j) =
        t ^ (j - 1) * (x ^ j * (((j.factorial : ℕ) : ℂ_[p]))⁻¹ *
          coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j)) := by ring
    rw [e1, norm_mul, norm_pow, mul_assoc]
    calc ‖t‖ ^ (j - 1) * (‖x ^ j * (((j.factorial : ℕ) : ℂ_[p]))⁻¹ *
            coeff (single 0 n) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ^ j)‖ * r ^ n)
          ≤ ‖t‖ ^ (j - 1) * A ^ j := mul_le_mul_of_nonneg_left hterm (pow_nonneg (norm_nonneg _) _)
      _ = ‖t‖ * A ^ 2 * (‖t‖ * A) ^ (j - 2) := by
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
          rw [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega]
          ring
      _ ≤ ‖t‖ * A ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg (norm_nonneg _) hA0) htA) hC0
      _ = ‖t‖ * A ^ 2 := mul_one _
  · rw [norm_zero]; exact div_nonneg hC0 hpos.le

end

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx
