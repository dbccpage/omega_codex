import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Convergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
open AbsoluteGrothendieck.OpenSubgroupModule.Sec
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mul_pow_add_two_le_of_le_quarter (k : ℕ) {c t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4) (h1 : c ≤ (k : ℝ) + 2) :
    c * t ^ (k + 1 + 1) ≤ t * (2 * t) := by
  have h2 : t ^ k ≤ (1 / 4) ^ k := pow_le_pow_left₀ ht ht4 _
  have h3 := add_two_mul_quarter_pow_le_half k
  rw [pow_succ] at h3
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc c * t ^ (k + 1 + 1) ≤ ((k : ℝ) + 2) * ((1 / 4) ^ k * (t * t)) := by
        rw [pow_succ, pow_succ, mul_assoc]
        gcongr
    _ = (((k : ℝ) + 2) * ((1 / 4) ^ k * (1 / 4))) * (4 * (t * t)) := by ring
    _ ≤ (1 / 2) * (4 * (t * t)) := by gcongr
    _ = _ := by ring

theorem tsum_eq_zero_add_one_add {f : ℕ → ℂ_[p]} (hf : Summable f) : ∑' k, f k = f 0 + (f 1 + ∑' k, f (k + 1 + 1)) := by
  have h1 : Summable fun k => f (k + 1) := (summable_nat_add_iff 1).mpr hf
  rw [hf.tsum_eq_zero_add, h1.tsum_eq_zero_add]

theorem norm_tsum_le_of_forall_norm_le {f : ℕ → ℂ_[p]} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, ‖f k‖ ≤ B) : ‖∑' k, f k‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB hf

theorem norm_logOneAddCoeff_mul_pow_le (x : ℂ_[p]) (hu : ‖x‖ ≤ 1 / 4) (k : ℕ) :
    ‖logOneAddCoeff p (k + 1 + 1) * x ^ (k + 1 + 1)‖ ≤ ‖x‖ * (2 * ‖x‖) := by
  rw [norm_mul, norm_pow]
  have h1 : ‖logOneAddCoeff p (k + 1 + 1)‖ ≤ (k : ℝ) + 2 := by
    have := norm_logOneAddCoeff_le (p := p) (k + 1 + 1)
    push_cast at this
    linarith
  exact mul_pow_add_two_le_of_le_quarter k (norm_nonneg x) hu h1

theorem logOneAddCoeff_zero : logOneAddCoeff p 0 = 0 := by unfold logOneAddCoeff; exact if_pos rfl

theorem logOneAddCoeff_one : logOneAddCoeff p 1 = 1 := by
  unfold logOneAddCoeff
  rw [if_neg one_ne_zero, Nat.cast_one, div_one, pow_succ, pow_one, neg_mul_neg, mul_one]

theorem log_aux (x : ℂ_[p]) (hu : ‖x‖ ≤ 1 / 4) :
    ‖(∑' k : ℕ, logOneAddCoeff p k * x ^ k) - x‖ ≤ ‖x‖ * (2 * ‖x‖) := by
  have hx1 : ‖x‖ < 1 := by linarith
  have e := tsum_eq_zero_add_one_add (summable_logOneAddCoeff_mul_pow (p := p) hx1)
  have hT := norm_tsum_le_of_forall_norm_le (mul_nonneg (norm_nonneg x) (mul_nonneg zero_le_two (norm_nonneg x))) (norm_logOneAddCoeff_mul_pow_le x hu)
  rw [logOneAddCoeff_zero, logOneAddCoeff_one, zero_mul, zero_add, one_mul, pow_one] at e
  rw [sub_eq_of_eq_add' e]
  exact hT

theorem norm_padicLogSeries_sub_le {u : ℂ_[p]} (hu : ‖u - 1‖ ≤ 1 / 4) : ‖padicLogSeries p u - (u - 1)‖ ≤ ‖u - 1‖ * (2 * ‖u - 1‖) := by
  rw [padicLogSeries_eq (by linarith)]
  exact log_aux _ hu

theorem padicLogSeries_PD_zero_of_PD_one {a : padicInertiaSubgroup p → ℂ_[p]} {t : ℂ_[p]} (h : hasCyclotomicDeriv a 1 t) :
    hasCyclotomicDeriv (fun σ => padicLogSeries p (a σ)) 0 t := by
  have ha := tendsto_of_hasCyclotomicDeriv h
  obtain ⟨⟨L, hL, hf⟩, hl⟩ := h
  refine ⟨⟨L, hL, fun σ hσ h1 => by beta_reduce; rw [hf σ hσ h1, padicLogSeries_one]⟩, ?_⟩
  have h0 : Tendsto (fun σ => ‖a σ - 1‖) (sc_l p) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 ha
  have h1 : Tendsto (fun σ => ‖sc_q σ • (a σ - 1)‖ * (2 * ‖a σ - 1‖)) (sc_l p) (𝓝 0) := by
    simpa using hl.norm.mul (h0.const_mul 2)
  have h2 : Tendsto (fun σ => sc_q σ • (padicLogSeries p (a σ) - (a σ - 1))) (sc_l p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [h0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with σ hσ
    rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_padicLogSeries_sub_le hσ) (norm_nonneg _)
  have h3 := h2.add hl
  rw [zero_add] at h3
  refine h3.congr fun σ => ?_
  simp only [smul_eq_mul]; ring

end
end AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
