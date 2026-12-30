import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.MaximalIdealPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices MvPowerSeries Filter Topology
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem padicInt_pow_dvd_iff_norm_le (j : ℕ) (x : ℤ_[p]) : (p : ℤ_[p]) ^ j ∣ x ↔ ‖x‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem dvd_open (j : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ j ∣ x} := by
  have : {x : ℤ_[p] | (p : ℤ_[p]) ^ j ∣ x} = PadicInt.toZModPow j ⁻¹' {0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [this]
  exact (isLocallyConstant_toZModPow₃ (p := p) j).isOpen_fiber 0

theorem mem_maximalIdeal_pow_iff_dvd_coeff (k : ℕ) (f : padicIntMvPowerSeries p h) :
    f ∈ padicSeriesMaximalIdeal p h ^ k ↔ ∀ M : Fin h →₀ ℕ, (p : ℤ_[p]) ^ (k - M.degree) ∣ coeff M f :=
  ⟨fun hf => maximalIdeal_pow_le_coeffDvdIdeal (p := p) k hf, fun hf => coeffDvdIdeal_le (p := p) k hf⟩

theorem isOpen_maximalIdeal_pow_mvPowerSeries (k : ℕ) : IsOpen {f : padicIntMvPowerSeries p h | f ∈ padicSeriesMaximalIdeal p h ^ k} := by
  have e : {f : padicIntMvPowerSeries p h | f ∈ padicSeriesMaximalIdeal p h ^ k} =
      ⋂ M ∈ {M : Fin h →₀ ℕ | M.degree < k}, (coeff M) ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ (k - M.degree) ∣ x} := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, mem_maximalIdeal_pow_iff_dvd_coeff]
    refine ⟨fun H M _ => H M, fun H M => ?_⟩
    by_cases hM : M.degree < k
    · exact H M hM
    · rw [Nat.sub_eq_zero_of_le (not_lt.mp hM), pow_zero]
      exact one_dvd _
  rw [e]
  exact (Finsupp.finite_of_degree_lt k).isOpen_biInter fun M _ =>
    (dvd_open _).preimage (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] M)

theorem isLocallyConstant_mk_maximalIdeal_pow {Y : Type} [TopologicalSpace Y] {f : Y → padicIntMvPowerSeries p h} (hf : Continuous f) (k : ℕ) :
    IsLocallyConstant fun y => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (f y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ho : IsOpen ((fun y => f y - f x) ⁻¹' {g : padicIntMvPowerSeries p h | g ∈ padicSeriesMaximalIdeal p h ^ k}) :=
    (isOpen_maximalIdeal_pow_mvPowerSeries k).preimage (hf.sub continuous_const)
  have hx : x ∈ (fun y => f y - f x) ⁻¹' {g : padicIntMvPowerSeries p h | g ∈ padicSeriesMaximalIdeal p h ^ k} := by
    simp only [Set.mem_preimage, Set.mem_setOf_eq, sub_self]
    exact Ideal.zero_mem _
  filter_upwards [ho.mem_nhds hx] with y hy
  exact Ideal.Quotient.eq.mpr hy

theorem continuous_of_isLocallyConstant_mk_pow {Y : Type} [TopologicalSpace Y] {f : Y → padicIntMvPowerSeries p h}
    (hf : ∀ k, IsLocallyConstant fun y => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (f y)) : Continuous f := by
  refine continuous_pi fun M => ?_
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p))
  have hk := (hf (j + M.degree)).eventually_eq x
  filter_upwards [hk] with y hy
  have hm := (mem_maximalIdeal_pow_iff_dvd_coeff (j + M.degree) (f y - f x)).mp (Ideal.Quotient.eq.mp hy) M
  rw [Nat.add_sub_cancel, padicInt_pow_dvd_iff_norm_le, map_sub] at hm
  rw [dist_eq_norm]
  refine lt_of_le_of_lt hm ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hj

end
end AbsoluteGrothendieck.W71.Du
