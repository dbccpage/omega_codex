import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.NonvanishingOnLine.TranslationComposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.CyclotomicFieldClosed

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0 MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def torsionCoordinateField (ζ : Fin h → ℂ_[p]) : IntermediateField ℚ_[p] ℂ_[p] := IntermediateField.adjoin ℚ_[p] (Set.range ζ)

theorem finiteDimensional_torsionPointField {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) : FiniteDimensional ℚ_[p] (torsionCoordinateField ζ) := by
  obtain ⟨n, hn⟩ := hζ
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  haveI : Finite (Set.range ζ) := (Set.finite_range ζ).to_subtype
  refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
  obtain ⟨i, rfl⟩ := hx
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hpos.ne', ?_⟩
  rw [← Polynomial.aeval_def]
  simp [hn i]

theorem isClosed_torsionPointField {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) : IsClosed ((torsionCoordinateField ζ : Set ℂ_[p])) := by
  haveI := finiteDimensional_torsionPointField hζ
  have e : ((torsionCoordinateField ζ : IntermediateField ℚ_[p] ℂ_[p]) : Set ℂ_[p]) =
      ((torsionCoordinateField ζ).toSubalgebra.toSubmodule : Set ℂ_[p]) := rfl
  rw [e]
  exact Submodule.closed_of_finiteDimensional _

theorem tsum_mem_torsionPointField {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {ι : Type} (f : ι → ℂ_[p])
    (hf : ∀ i, f i ∈ torsionCoordinateField ζ) : ∑' i, f i ∈ torsionCoordinateField ζ := by
  by_cases hs : Summable f
  · exact (isClosed_torsionPointField hζ).mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun s => sum_mem fun i _ => hf i)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact zero_mem _

theorem norm_coeff_shift_iA_le_one {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (g : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) :
    ‖coeff I (shift p ζ (iA p g))‖ ≤ 1 := by
  have key : ‖I.prod fun s m => ζ s ^ m‖ = 1 := by
    rw [Finsupp.prod, norm_prod]
    simp [norm_pow, norm_torsionPoint_eq_one hζ]
  rw [shift_eq_rescale_taylorSeriesAt, coeff_rescale, norm_mul, key, one_mul]
  exact AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.norm_coeff_taylorSeriesAt_le_one (fun i => (norm_torsionPoint_sub_one_lt_one hζ i).le) (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.polydisc_tay_int g) I

theorem coeff_shift_iA_mem_torsionPointField {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (g : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) :
    coeff I (shift p ζ (iA p g)) ∈ torsionCoordinateField ζ := by
  have hz : ∀ i, ζ i ∈ torsionCoordinateField ζ := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  change (∑' J : Fin h →₀ ℕ, coeff J (iA p g) * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) *
    (ζ i - 1) ^ (J i - I i) * ζ i ^ I i) ∈ _
  refine tsum_mem_torsionPointField hζ _ fun J => mul_mem ?_ (prod_mem fun i _ => mul_mem (mul_mem (natCast_mem _ _)
    (pow_mem (sub_mem (hz i) (one_mem _)) _)) (pow_mem (hz i) _))
  unfold iA
  rw [coeff_map]
  exact IntermediateField.algebraMap_mem _ _

end
end AbsoluteGrothendieck.TransportRankOne.Res
