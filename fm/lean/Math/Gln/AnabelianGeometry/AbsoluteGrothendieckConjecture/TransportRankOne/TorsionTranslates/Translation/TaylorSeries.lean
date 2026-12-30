import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.TaylorSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.LogarithmCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.RingHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0 MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rs_pos {r : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p) : 0 < r := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact lt_of_lt_of_le (by positivity) hr.1

theorem norm_torsionPoint_sub_one_lt_one {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (i : Fin h) : ‖ζ i - 1‖ < 1 := by
  obtain ⟨n, hn⟩ := hζ
  exact AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B.norm_torsion_sub_one_lt_one (hn i)

theorem norm_torsionPoint_eq_one {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (i : Fin h) : ‖ζ i‖ = 1 := by
  obtain ⟨n, hn⟩ := hζ
  have h1 : ‖ζ i‖ ^ (p ^ n) = 1 := by rw [← norm_pow, hn i, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h1

theorem exists_admissibleRadius_of_torsionPoint {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {s : ℝ} (hs : s < 1) :
    ∃ r' ∈ admissibleNormRadii ℂ_[p] p, s ≤ r' ∧ ∀ i, ‖ζ i - 1‖ ≤ r' := by
  obtain ⟨r0, -, hr01, hr0⟩ := AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.tay_rad (fun i => ζ i - 1) (norm_torsionPoint_sub_one_lt_one hζ)
  obtain ⟨r', hr', hle⟩ := AbsoluteGrothendieck.SenFunctionGaussPoints.U.a4_radius_above (p := p) (max_lt hs hr01)
  exact ⟨r', hr', (le_max_left _ _).trans hle, fun i => (hr0 i).trans ((le_max_right _ _).trans hle)⟩

theorem shift_eq_rescale_taylorSeriesAt {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    shift p ζ f = rescale ζ (taylorSeriesAt (fun i => ζ i - 1) f) := by
  ext I
  rw [coeff_rescale, taylorSeriesAt_coeff]
  change (∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) *
    (ζ i - 1) ^ (J i - I i) * ζ i ^ I i) = _
  unfold taylorCoeffAt
  rw [← tsum_mul_left, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine tsum_congr fun J => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem rescale_mem_tateAlgebraEqualRadius {h : ℕ} {a : Fin h → ℂ_[p]} (ha : ∀ i, ‖a i‖ = 1) {r : ℝ} {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) : rescale a f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  show IsRestricted _ _
  have hf' : IsRestricted (fun _ : Fin h => r) f := hf
  unfold IsRestricted at hf' ⊢
  refine hf'.congr fun t => ?_
  have key : ‖t.prod fun s m => a s ^ m‖ = 1 := by
    rw [Finsupp.prod, norm_prod]
    simp [norm_pow, ha]
  rw [coeff_rescale, norm_mul, key, one_mul]

theorem Hd_shift₂ {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) :
    ConvergesOnOpenPolydisc₂ p (shift p ζ f) := by
  intro r hr
  obtain ⟨r', hr', hrr, hz⟩ := exists_admissibleRadius_of_torsionPoint hζ hr.2.1
  rw [shift_eq_rescale_taylorSeriesAt]
  exact rescale_mem_tateAlgebraEqualRadius (norm_torsionPoint_eq_one hζ)
    (AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.taylorSeriesAt_mem_and_gaussNorm_le (rs_pos hr) hrr hz (hf r' hr')).1

theorem constantCoeff_shift₂ {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    constantCoeff (shift p ζ f) = evZ p ζ f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change (∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, (((J i).choose ((0 : Fin h →₀ ℕ) i) : ℕ) : ℂ_[p]) *
    (ζ i - 1) ^ (J i - (0 : Fin h →₀ ℕ) i) * ζ i ^ (0 : Fin h →₀ ℕ) i) = _
  unfold evZ AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalCpPowerSeries
  refine tsum_congr fun J => ?_
  simp

theorem shift_one_eq_self {h : ℕ} (f : padicComplexPowerSeries p h) : shift p 1 f = f := by
  ext I
  change (∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) *
    ((1 : Fin h → ℂ_[p]) i - 1) ^ (J i - I i) * (1 : Fin h → ℂ_[p]) i ^ I i) = _
  rw [tsum_eq_single I]
  · simp
  · intro J hJ
    obtain ⟨i, hi⟩ : ∃ i, J i ≠ I i := by
      by_contra hc
      push Not at hc
      exact hJ (Finsupp.ext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · have : J i - I i ≠ 0 := by omega
      simp [this]

theorem Hd_iA {h : ℕ} (f : padicIntMvPowerSeries p h) : ConvergesOnOpenPolydisc₂ p (iA p f) := fun r hr =>
  mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ (rs_pos hr) hr.2.1 (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.polydisc_tay_int f)

theorem Hd_log₂ {h : ℕ} (i : Fin h) : ConvergesOnOpenPolydisc₂ p (logOneAddX₂ p i) := fun r hr =>
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.log_one_add_X_mem_tateAlgebra i (rs_pos hr).le hr.2.1

end
end AbsoluteGrothendieck.TransportRankOne.Res
