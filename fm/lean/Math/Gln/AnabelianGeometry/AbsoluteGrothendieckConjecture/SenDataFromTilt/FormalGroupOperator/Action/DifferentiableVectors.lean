import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Action.NormBound

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)

theorem cm_chi_conj (τ σ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (τ⁻¹ * σ * τ) = inertiaCyclotomicCharVal p σ := by
  have : inertiaCyclotomicChar p (τ⁻¹ * σ * τ) = inertiaCyclotomicChar p σ := by
    rw [map_mul, map_mul, map_inv, mul_comm (_⁻¹) _, mul_assoc, inv_mul_cancel, mul_one]
  simp only [inertiaCyclotomicCharVal, this]

theorem cm_tate_C (r : ℝ) (c : ℂ_[p]) :
    (C c : (rankOneBaseCp p).PS) ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r :=
  MvPowerSeries.isRestricted_C _ c

theorem cm_fix_inv (τ : padicInertiaSubgroup p) (a : ℤ_[p]) :
    τ • ((rankOneBaseCp p).ι a)⁻¹ = ((rankOneBaseCp p).ι a)⁻¹ := by
  show MulSemiringAction.toRingHom _ ℂ_[p] τ ((rankOneBaseCp p).ι a)⁻¹ = _
  rw [map_inv₀, MulSemiringAction.toRingHom_apply, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix]

theorem cm_diff_conj {R : ℕ} {H0 H : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isSenGaloisData p R H0 U)
    (hH : H ≤ H0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {τ : padicInertiaSubgroup p} (hτ : τ ∈ H)
    {v w : Fin R → (rankOneBaseCp p).PS} (hd : hasSenDerivative₂ p hp3 r H U v w) :
    hasSenDerivative₂ p hp3 r H U (senSemilinearAction p hp3 U τ v) (senSemilinearAction p hp3 U τ w) := by
  obtain ⟨hv, hw, Hv, hHv, hHvH, hfix, hlim⟩ := hd
  set c : padicInertiaSubgroup p → padicInertiaSubgroup p := fun σ => τ⁻¹ * σ * τ with hc
  have hcc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  set Hv' : Subgroup (padicInertiaSubgroup p) := Hv.comap (MulAut.conj τ⁻¹).toMonoidHom with hHv'
  have hmem : ∀ σ, σ ∈ Hv' ↔ c σ ∈ Hv := by
    intro σ
    rw [hHv', Subgroup.mem_comap]
    simp [hc]
  have hτ0 : τ ∈ H0 := hH hτ
  have hHv'H : ∀ σ ∈ Hv', σ ∈ H := by
    intro σ hσ
    have h1 : c σ ∈ H := hHvH ((hmem σ).1 hσ)
    have : σ = τ * c σ * τ⁻¹ := by simp [hc, mul_assoc]
    rw [this]
    exact H.mul_mem (H.mul_mem hτ h1) (H.inv_mem hτ)
  have hconj : ∀ σ ∈ Hv', senSemilinearAction p hp3 U σ (senSemilinearAction p hp3 U τ v) =
      senSemilinearAction p hp3 U τ (senSemilinearAction p hp3 U (c σ) v) := by
    intro σ hσ
    have hσ0 : σ ∈ H0 := hH (hHv'H σ hσ)
    have hc0 : c σ ∈ H0 := hH (hHvH ((hmem σ).1 hσ))
    rw [← cm_rho_mul hp3 hG hσ0 hτ0, ← cm_rho_mul hp3 hG hτ0 hc0]
    congr 1
    simp [hc, mul_assoc]
  have hvb := fun σ => cm_rho_bd hp3 U σ hr0 hr1 v hv
  refine ⟨(cm_rho_bd hp3 U τ hr0 hr1 v hv).1, (cm_rho_bd hp3 U τ hr0 hr1 w hw).1, Hv',
    ?_, hHv'H, ?_, ?_⟩
  · have : (Hv' : Set (padicInertiaSubgroup p)) = c ⁻¹' (Hv : Set (padicInertiaSubgroup p)) := by
      ext σ
      exact hmem σ
    rw [this]
    exact hHv.preimage hcc
  · intro σ hσ hχ
    rw [hconj σ hσ, hfix (c σ) ((hmem σ).1 hσ) (by rw [cm_chi_conj]; exact hχ)]
  · set F : padicInertiaSubgroup p → Fin R → (rankOneBaseCp p).PS := fun σ => fun i =>
      MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (senSemilinearAction p hp3 U σ v i - v i) - w i
      with hF
    have hFm : ∀ σ i, F σ i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun σ i =>
      Subring.sub_mem _ (Subring.mul_mem _ (cm_tate_C r _)
        (Subring.sub_mem _ ((hvb σ).1 i) (hv i))) (hw i)
    have htc : Tendsto c (𝓝[{σ | σ ∈ Hv' ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1)
        (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : c 1 = 1 := by simp [hc]
        have := hcc.tendsto 1
        rw [h1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact ⟨(hmem σ).1 hσ.1, by rw [cm_chi_conj]; exact hσ.2⟩
    have hlim' := hlim.comp htc
    refine squeeze_zero' (Eventually.of_forall fun σ => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r _) ?_ hlim'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have heq : (fun i => MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
        (senSemilinearAction p hp3 U σ (senSemilinearAction p hp3 U τ v) i - senSemilinearAction p hp3 U τ v i) -
          senSemilinearAction p hp3 U τ w i) = senSemilinearAction p hp3 U τ (F (c σ)) := by
      rw [hconj σ hσ.1, hF]
      simp only
      rw [cm_chi_conj]
      have e1 : (fun i => MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          (senSemilinearAction p hp3 U (c σ) v i - v i) - w i) =
          (fun i => MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
            (senSemilinearAction p hp3 U (c σ) v - v) i) - w := rfl
      rw [e1, cm_rho_sub, cm_rho_smul, cm_rho_sub, cm_fix_inv]
      rfl
    rw [heq]
    exact (cm_rho_bd hp3 U τ hr0 hr1 _ (hFm (c σ))).2

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
