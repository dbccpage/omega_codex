import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.ProductRule

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ}

theorem differenceQuotientLimit_prod (hr : 0 < r) {L : Filter (padicInertiaSubgroup p)}
    (hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) L (𝓝 0))
    (hne : ∀ᶠ σ in L, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {F : ι → padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p]}
    {f f' : ι → MvPowerSeries (Fin g) ℂ_[p]} (h : ∀ k ∈ s, cyclotomicDiffQuotientTendsto r L (F k) (f k) (f' k)) :
    cyclotomicDiffQuotientTendsto r L (fun σ => ∏ k ∈ s, F k σ) (∏ k ∈ s, f k)
      (∑ k ∈ s, f' k * ∏ i ∈ s.erase k, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    exact differenceQuotientLimit_const (Subring.one_mem _)
  | insert a s ha ih =>
    simp only [prod_insert ha]
    rw [sum_mul_prod_erase_insert f f' ha]
    exact differenceQuotientLimit_mul hr hχ hne (h a (mem_insert_self a s)) (ih fun k hk => h k (mem_insert_of_mem hk))

theorem differenceQuotientLimit_const_mul (hr : 0 < r) {L : Filter (padicInertiaSubgroup p)}
    (hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) L (𝓝 0))
    (hne : ∀ᶠ σ in L, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0) {c : MvPowerSeries (Fin g) ℂ_[p]}
    (hc : c ∈ tateAlgebraEqualRadius ℂ_[p] g r) {F : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p]}
    {f f' : MvPowerSeries (Fin g) ℂ_[p]} (hF : cyclotomicDiffQuotientTendsto r L F f f') :
    cyclotomicDiffQuotientTendsto r L (fun σ => c * F σ) (c * f) (c * f') := by
  have h := differenceQuotientLimit_mul hr hχ hne (differenceQuotientLimit_const (L := L) hc) hF
  rw [zero_mul, zero_add] at h
  exact h

theorem differenceQuotientLimit_det (hr : 0 < r) {L : Filter (padicInertiaSubgroup p)}
    (hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) L (𝓝 0))
    (hne : ∀ᶠ σ in L, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0) {R : ℕ}
    (M : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (V W : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (h : ∀ i j, cyclotomicDiffQuotientTendsto r L (fun σ => M σ i j) (V i j) (W i j)) :
    cyclotomicDiffQuotientTendsto r L (fun σ => (M σ).det) V.det (∑ j, (Matrix.updateCol V j (fun i => W i j)).det) := by
  rw [sum_det_updateCol_eq_sum_perm]
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine differenceQuotientLimit_sum hr _ fun π _ => ?_
  exact differenceQuotientLimit_const_mul hr hχ hne (intCast_mem _ _) (differenceQuotientLimit_prod hr hχ hne _ fun k _ => h _ _)

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
