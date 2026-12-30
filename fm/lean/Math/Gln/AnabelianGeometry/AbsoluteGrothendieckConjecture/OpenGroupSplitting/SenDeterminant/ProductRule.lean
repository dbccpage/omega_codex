import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.DifferenceQuotients

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ}

local notation "𝔾" x:max => polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) x

theorem differenceQuotientLimit_mul (hr : 0 < r) {L : Filter (padicInertiaSubgroup p)}
    (hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) L (𝓝 0))
    (hne : ∀ᶠ σ in L, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0)
    {F G : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p]} {f f' h h' : MvPowerSeries (Fin g) ℂ_[p]}
    (hF : cyclotomicDiffQuotientTendsto r L F f f') (hG : cyclotomicDiffQuotientTendsto r L G h h') :
    cyclotomicDiffQuotientTendsto r L (fun σ => F σ * G σ) (f * h) (f' * h + f * h') := by
  obtain ⟨hF1, hf, hf', hFt⟩ := hF
  obtain ⟨hG1, hh, hh', hGt⟩ := hG
  set T := tateAlgebraEqualRadius ℂ_[p] g r with hT
  refine ⟨fun σ => T.mul_mem (hF1 σ) (hG1 σ), T.mul_mem hf hh,
    T.add_mem (T.mul_mem hf' hh) (T.mul_mem hf hh'), ?_⟩
  set a : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] := fun σ =>
    C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with ha
  have key := ((hFt.mul ((tendsto_const_nhds (x := 𝔾 h)).max (hχ.mul (hGt.max
    (tendsto_const_nhds (x := 𝔾 h')))))).max ((tendsto_const_nhds (x := 𝔾 f')).mul
    (hχ.mul (hGt.max (tendsto_const_nhds (x := 𝔾 h')))))).max
    ((tendsto_const_nhds (x := 𝔾 f)).mul hGt)
  have hB : Tendsto (fun σ => max (max
      (𝔾 (a σ * (F σ - f) - f') * max (𝔾 h) (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ *
        max (𝔾 (a σ * (G σ - h) - h')) (𝔾 h')))
      (𝔾 f' * (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ * max (𝔾 (a σ * (G σ - h) - h')) (𝔾 h'))))
      (𝔾 f * 𝔾 (a σ * (G σ - h) - h'))) L (𝓝 0) := by
    convert key using 2
    simp
  refine squeeze_zero' (Eventually.of_forall fun σ => polyradiusGaussNorm_nonneg _ _) ?_ hB
  filter_upwards [hne] with σ hσ
  have hba : C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) * a σ = 1 := by
    rw [ha]
    dsimp only
    rw [← map_mul, mul_inv_cancel₀ hσ, map_one]
  have haT : a σ ∈ T := C_mem_tateAlgebraEqualRadius₄ _
  have hbT : (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) : MvPowerSeries (Fin g) ℂ_[p]) ∈ T :=
    C_mem_tateAlgebraEqualRadius₄ _
  have hXT : a σ * (F σ - f) - f' ∈ T := T.sub_mem (T.mul_mem haT (T.sub_mem (hF1 σ) hf)) hf'
  have hYT : a σ * (G σ - h) - h' ∈ T := T.sub_mem (T.mul_mem haT (T.sub_mem (hG1 σ) hh)) hh'
  have hYh : a σ * (G σ - h) - h' + h' ∈ T := T.add_mem hYT hh'
  have hrv : G σ - h = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) * (a σ * (G σ - h) - h' + h') := by
    rw [sub_add_cancel, ← mul_assoc, hba, one_mul]
  have hbY : 𝔾 (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) * (a σ * (G σ - h) - h' + h')) ≤
      ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ * max (𝔾 (a σ * (G σ - h) - h')) (𝔾 h') := by
    rw [gaussNorm_equalRadius_mul hr hbT hYh, gaussNorm_equalRadius_C]
    exact mul_le_mul_of_nonneg_left (gaussNorm_equalRadius_add_le_max hr hYT hh') (norm_nonneg _)
  have hGb : 𝔾 (G σ) ≤ max (𝔾 h) (‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖ *
      max (𝔾 (a σ * (G σ - h) - h')) (𝔾 h')) := by
    have e : G σ = h + C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) * (a σ * (G σ - h) - h' + h') := by
      rw [← hrv]; ring
    conv_lhs => rw [e]
    exact (gaussNorm_equalRadius_add_le_max hr hh (T.mul_mem hbT hYh)).trans (max_le_max le_rfl hbY)
  have e : a σ * (F σ * G σ - f * h) - (f' * h + f * h') = (a σ * (F σ - f) - f') * G σ +
      f' * (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) * (a σ * (G σ - h) - h' + h')) +
      f * (a σ * (G σ - h) - h') := by
    rw [← hrv]; ring
  rw [e]
  have hx1 : (a σ * (F σ - f) - f') * G σ ∈ T := T.mul_mem hXT (hG1 σ)
  have hx2 : f' * (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)) * (a σ * (G σ - h) - h' + h')) ∈ T :=
    T.mul_mem hf' (T.mul_mem hbT hYh)
  have hx3 : f * (a σ * (G σ - h) - h') ∈ T := T.mul_mem hf hYT
  refine (gaussNorm_equalRadius_add_le_max hr (T.add_mem hx1 hx2) hx3).trans (max_le_max
    ((gaussNorm_equalRadius_add_le_max hr hx1 hx2).trans (max_le_max ?_ ?_)) ?_)
  · rw [gaussNorm_equalRadius_mul hr hXT (hG1 σ)]
    exact mul_le_mul_of_nonneg_left hGb (polyradiusGaussNorm_nonneg _ _)
  · rw [gaussNorm_equalRadius_mul hr hf' (T.mul_mem hbT hYh)]
    exact mul_le_mul_of_nonneg_left hbY (polyradiusGaussNorm_nonneg _ _)
  · rw [gaussNorm_equalRadius_mul hr hf hYT]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
