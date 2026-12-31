import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.Multiplicativity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TruncationEigenvectors

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem taylorSeries_apply_eq_taylorCoeffAt (z : Fin g → ℂ_[p]) (f : padicIntMvPowerSeries p g) (I : Fin g →₀ ℕ) :
    padicSeriesTaylorCoeff p z f I = taylorCoeffAt z (MvPowerSeries.map (rankOneBaseCp p).ι f) I := by
  simp only [padicSeriesTaylorCoeff, taylorCoeffAt, coeff_map]

theorem polydisc_tay_coeff (z : Fin g → ℂ_[p]) (f : padicIntMvPowerSeries p g) (I : Fin g →₀ ℕ) :
    coeff I (taylorShift p z f) = taylorCoeffAt z (MvPowerSeries.map (rankOneBaseCp p).ι f) I :=
  taylorSeries_apply_eq_taylorCoeffAt z f I

theorem polydisc_tay_int (f : padicIntMvPowerSeries p g) (I : Fin g →₀ ℕ) :
    ‖coeff I (MvPowerSeries.map (rankOneBaseCp p).ι f)‖ ≤ 1 := by
  rw [coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
  exact PadicInt.norm_le_one _

theorem tay_rad (z : Fin g → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖z i‖ ≤ r := by
  classical
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, M < 1 ∧ ∀ i, ‖z i‖ ≤ M := by
    rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · exact ⟨0, zero_lt_one, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i0, -, hi0⟩ :=
        Finset.exists_max_image Finset.univ (fun i => ‖z i‖) Finset.univ_nonempty
      exact ⟨‖z i0‖, hz i0, fun i => hi0 i (Finset.mem_univ _)⟩
  have h0 := le_max_right M 0
  have h1 := max_lt hM1 zero_lt_one
  refine ⟨(1 + max M 0) / 2, by linarith, by linarith, fun i => ?_⟩
  have := hM i
  have := le_max_left M 0
  linarith

theorem P3_proof : taylorShiftMultiplicative p := by
  intro g z hz f f'
  obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad z hz
  have hm : ∀ F : padicIntMvPowerSeries p g, MvPowerSeries.map (rankOneBaseCp p).ι F ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
    fun F => mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int F)
  refine ⟨?_, ?_, ?_⟩
  · ext K
    rw [coeff_mul, polydisc_tay_coeff, map_mul, taylorCoeffAt_mul_eq_cauchyProductCoeff hr0 hzr (hm f) (hm f') K]
    unfold cauchyProductCoeff
    simp only [polydisc_tay_coeff]
  · ext K
    rw [map_add (coeff K), polydisc_tay_coeff, polydisc_tay_coeff, polydisc_tay_coeff, map_add,
      taylorCoeffAt_add hr0 hzr (hm f) (hm f') K]
  · ext K
    rw [polydisc_tay_coeff, map_one, ← MvPowerSeries.monomial_zero_one, taylorCoeffAt_monomial₂, one_mul]
    simp [translatedMonomial]

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
