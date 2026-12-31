import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.SubstitutionLinearTerms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Compactness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.TorsionPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.Values
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ev_eq_taylor_zero {h : ℕ} (ξ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) :
    ev p ξ f = padicSeriesTaylorCoeff p (fun i => ξ i - 1) f 0 := by
  simp [ev, AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalPadicIntSeries, padicSeriesTaylorCoeff]

theorem norm_taylor_zero_le_pow_of_le_order {h : ℕ} {z : Fin h → ℂ_[p]} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hzr : ∀ i, ‖z i‖ ≤ r) (g : padicIntMvPowerSeries p h) (N : ℕ) (hg : (N : ℕ∞) ≤ g.order) :
    ‖padicSeriesTaylorCoeff p z g 0‖ ≤ r ^ N := by
  rw [taylorSeries_apply_eq_taylorCoeffAt]
  have hF := mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int g)
  have h1 := norm_taylorCoeffAt_le hr0 hzr hF 0
  rw [multiIndexTotalDegree_zero, pow_zero, div_one] at h1
  refine h1.trans (polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le (pow_nonneg hr0.le N) fun t => ?_)
  by_cases ht : N ≤ multiIndexTotalDegree t
  · calc ‖coeff t (MvPowerSeries.map (rankOneBaseCp p).ι g)‖ * r ^ multiIndexTotalDegree t ≤ 1 * r ^ N :=
        mul_le_mul (polydisc_tay_int g t) (pow_le_pow_of_le_one hr0.le hr1.le ht) (by positivity)
          zero_le_one
      _ = r ^ N := one_mul _
  · have hc : coeff t g = 0 := by
      apply coeff_of_lt_order
      have : ((Finsupp.degree t : ℕ) : ℕ∞) < N := by
        rw [Finsupp.degree_eq_sum, ← multiIndexTotalDegree_eq_sum]
        exact_mod_cast (not_le.1 ht)
      exact lt_of_lt_of_le this hg
    rw [coeff_map, hc, map_zero, norm_zero, zero_mul]
    exact pow_nonneg hr0.le N

theorem series_ringHom_ext_of_small_on_high_order {j : ℕ} (E1 E2 : padicIntMvPowerSeries p j →+* ℂ_[p]) (hC : ∀ a, E1 (C a) = E2 (C a))
    (hX : ∀ i, E1 (X i) = E2 (X i))
    (h1 : ∀ ε > 0, ∃ N : ℕ, ∀ g : padicIntMvPowerSeries p j, (N : ℕ∞) ≤ g.order → ‖E1 g‖ < ε)
    (h2 : ∀ ε > 0, ∃ N : ℕ, ∀ g : padicIntMvPowerSeries p j, (N : ℕ∞) ≤ g.order → ‖E2 g‖ < ε) (f : padicIntMvPowerSeries p j) :
    E1 f = E2 f := by
  have polarization_condition : ∀ q : MvPolynomial (Fin j) ℤ_[p], E1 (q : padicIntMvPowerSeries p j) = E2 (q : padicIntMvPowerSeries p j) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, hC]
    | add q q' hq hq' => rw [MvPolynomial.coe_add, map_add, map_add, hq, hq']
    | mul_X q i hq => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hq, hX]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (half_pos hε)
  set N := max N1 N2
  let q : MvPolynomial (Fin j) ℤ_[p] := truncTotal N f
  have hord : (N : ℕ∞) ≤ (f - (q : padicIntMvPowerSeries p j)).order := by
    refine nat_le_order fun d hd => ?_
    rw [map_sub, CompatibilityTheory.MvPolynomial.coeff_coe]
    show coeff d f - MvPolynomial.coeff d (truncTotal N f) = 0
    rw [CompatibilityTheory.MvPowerSeries.coeff_truncTotal f hd, sub_self]
  have e : E1 f - E2 f = E1 (f - q) - E2 (f - q) := by
    rw [map_sub, map_sub, polarization_condition]
    ring
  rw [dist_eq_norm, e]
  have a1 := hN1 _ (le_trans (by exact_mod_cast le_max_left N1 N2) hord)
  have a2 := hN2 _ (le_trans (by exact_mod_cast le_max_right N1 N2) hord)
  linarith [norm_sub_le (E1 (f - q)) (E2 (f - q))]

theorem tay_small {h : ℕ} (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ g : padicIntMvPowerSeries p h, (N : ℕ∞) ≤ g.order → ‖padicSeriesTaylorCoeff p z g 0‖ < ε := by
  intro ε hε
  obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad z hz
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
  exact ⟨N, fun g hg => lt_of_le_of_lt (norm_taylor_zero_le_pow_of_le_order hr0 hr1 hzr g N hg) hN⟩

theorem tay_lt_one {h : ℕ} (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (g : padicIntMvPowerSeries p h)
    (hg : constantCoeff g = 0) : ‖padicSeriesTaylorCoeff p z g 0‖ < 1 := by
  obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad z hz
  have := norm_taylor_zero_le_pow_of_le_order hr0 hr1 hzr g 1 (by exact_mod_cast one_le_order_of_constantCoeff_eq_zero g hg)
  rw [pow_one] at this
  exact lt_of_le_of_lt this hr1

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
