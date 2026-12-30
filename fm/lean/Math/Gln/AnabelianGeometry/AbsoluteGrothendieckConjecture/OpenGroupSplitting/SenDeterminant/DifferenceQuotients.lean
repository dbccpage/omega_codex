import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.LeibnizRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundedDerivations

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ}

local notation "𝔾" x:max => polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) x

def cyclotomicDiffQuotientTendsto (r : ℝ) (L : Filter (padicInertiaSubgroup p)) (F : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p])
    (f f' : MvPowerSeries (Fin g) ℂ_[p]) : Prop :=
  (∀ σ, F σ ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧ f ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧
  Tendsto (fun σ => polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r)
    (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (F σ - f) - f')) L (𝓝 0)

theorem gaussNorm_mvPowerSeries_zero : 𝔾 (0 : MvPowerSeries (Fin g) ℂ_[p]) = 0 := by
  have h := gaussNorm_equalRadius_C (p := p) (g := g) (r := r) 0
  rw [map_zero, norm_zero] at h
  exact h

theorem differenceQuotientLimit_const {L : Filter (padicInertiaSubgroup p)} {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) : cyclotomicDiffQuotientTendsto r L (fun _ => f) f 0 := by
  refine ⟨fun _ => hf, hf, Subring.zero_mem _, ?_⟩
  simp only [sub_self, mul_zero, sub_zero, gaussNorm_mvPowerSeries_zero]
  exact tendsto_const_nhds

theorem differenceQuotientLimit_add (hr : 0 < r) {L : Filter (padicInertiaSubgroup p)} {F G : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p]}
    {f f' h h' : MvPowerSeries (Fin g) ℂ_[p]} (hF : cyclotomicDiffQuotientTendsto r L F f f') (hG : cyclotomicDiffQuotientTendsto r L G h h') :
    cyclotomicDiffQuotientTendsto r L (fun σ => F σ + G σ) (f + h) (f' + h') := by
  obtain ⟨hF1, hf, hf', hFt⟩ := hF
  obtain ⟨hG1, hh, hh', hGt⟩ := hG
  set T := tateAlgebraEqualRadius ℂ_[p] g r
  refine ⟨fun σ => T.add_mem (hF1 σ) (hG1 σ), T.add_mem hf hh, T.add_mem hf' hh', ?_⟩
  have hm := hFt.max hGt
  rw [max_self] at hm
  refine squeeze_zero (fun σ => polyradiusGaussNorm_nonneg _ _) (fun σ => ?_) hm
  have e : C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (F σ + G σ - (f + h)) - (f' + h') =
      (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (F σ - f) - f') +
        (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (G σ - h) - h') := by ring
  rw [e]
  exact gaussNorm_equalRadius_add_le_max hr (T.sub_mem (T.mul_mem (C_mem_tateAlgebraEqualRadius₄ _) (T.sub_mem (hF1 σ) hf)) hf')
    (T.sub_mem (T.mul_mem (C_mem_tateAlgebraEqualRadius₄ _) (T.sub_mem (hG1 σ) hh)) hh')

theorem differenceQuotientLimit_sum (hr : 0 < r) {L : Filter (padicInertiaSubgroup p)} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {F : ι → padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p]} {f f' : ι → MvPowerSeries (Fin g) ℂ_[p]}
    (h : ∀ k ∈ s, cyclotomicDiffQuotientTendsto r L (F k) (f k) (f' k)) :
    cyclotomicDiffQuotientTendsto r L (fun σ => ∑ k ∈ s, F k σ) (∑ k ∈ s, f k) (∑ k ∈ s, f' k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact differenceQuotientLimit_const (Subring.zero_mem _)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact differenceQuotientLimit_add hr (h a (mem_insert_self a s)) (ih fun k hk => h k (mem_insert_of_mem hk))

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
