import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SeriesAction

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  {Y : leafFunctionData S L} {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p]}

theorem inertia_smul_iota_inv (τ : padicInertiaSubgroup p) (x : ℤ_[p]) : τ • (S.ι x)⁻¹ = (S.ι x)⁻¹ := by
  show MulSemiringAction.toRingHom _ ℂ_[p] τ (S.ι x)⁻¹ = _
  rw [map_inv₀, MulSemiringAction.toRingHom_apply, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix]

theorem chi_inertia_conj (τ σ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (τ⁻¹ * σ * τ) = inertiaCyclotomicCharVal p σ := by
  unfold inertiaCyclotomicCharVal
  congr 1
  rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

theorem differentiableVector_leafModuleAct (D : leibnizDerivativeData Y a H U c Th E)
    (ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ)
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) {v w : Fin R → S.PS}
    (hd : hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix U) v w) :
    hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix U) (cocycleTwistedAction₂ Y (leafModuleMatrix U) τ v) (cocycleTwistedAction₂ Y (leafModuleMatrix U) τ w) := by
  obtain ⟨hv, hw, Hv, hHv, hHvH, hfix, hlim⟩ := hd
  set cj : padicInertiaSubgroup p → padicInertiaSubgroup p := fun σ => τ⁻¹ * σ * τ with hcj
  have hcc : Continuous cj := (continuous_const.mul continuous_id).mul continuous_const
  set Hv' : Subgroup (padicInertiaSubgroup p) := Hv.comap (MulAut.conj τ⁻¹).toMonoidHom with hHv'
  have hmem : ∀ σ, σ ∈ Hv' ↔ cj σ ∈ Hv := by
    intro σ
    rw [hHv', Subgroup.mem_comap]
    simp [hcj]
  have hHv'H : ∀ σ ∈ Hv', σ ∈ H := by
    intro σ hσ
    have h1 : cj σ ∈ H := hHvH ((hmem σ).1 hσ)
    have : σ = τ * cj σ * τ⁻¹ := by simp [hcj, mul_assoc]
    rw [this]
    exact H.mul_mem (H.mul_mem hτ h1) (H.inv_mem hτ)
  have hconj : ∀ σ ∈ Hv', cocycleTwistedAction₂ Y (leafModuleMatrix U) σ (cocycleTwistedAction₂ Y (leafModuleMatrix U) τ v) =
      cocycleTwistedAction₂ Y (leafModuleMatrix U) τ (cocycleTwistedAction₂ Y (leafModuleMatrix U) (cj σ) v) := by
    intro σ hσ
    have hσ0 : σ ∈ H := hHv'H σ hσ
    have hc0 : cj σ ∈ H := hHvH ((hmem σ).1 hσ)
    rw [← leafModuleAct_mul D.hY ha hcoc hσ0 hτ, ← leafModuleAct_mul D.hY ha hcoc hτ hc0]
    congr 1
    simp [hcj, mul_assoc]
  have hvb := fun σ => vectorGaussNorm_leafModuleAct_le D.hR D.hY D.hc0 D.hc1 U σ v hv
  refine ⟨(hvb τ).1, (vectorGaussNorm_leafModuleAct_le D.hR D.hY D.hc0 D.hc1 U τ w hw).1, Hv', ?_, hHv'H, ?_, ?_⟩
  · have : (Hv' : Set (padicInertiaSubgroup p)) = cj ⁻¹' (Hv : Set (padicInertiaSubgroup p)) := by
      ext σ
      exact hmem σ
    rw [this]
    exact hHv.preimage hcc
  · intro σ hσ hχ
    rw [hconj σ hσ, hfix (cj σ) ((hmem σ).1 hσ) (by rw [chi_inertia_conj]; exact hχ)]
  · set F : padicInertiaSubgroup p → Fin R → S.PS := fun σ => fun i =>
      C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction₂ Y (leafModuleMatrix U) σ v i - v i) - w i with hF
    have hFm : ∀ σ i, F σ i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ := fun σ i =>
      Subring.sub_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _)
        (Subring.sub_mem _ ((hvb σ).1 i) (hv i))) (hw i)
    have htc : Tendsto cj (𝓝[{σ | σ ∈ Hv' ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1)
        (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : cj 1 = 1 := by simp [hcj]
        have := hcc.tendsto 1
        rw [h1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact ⟨(hmem σ).1 hσ.1, by rw [chi_inertia_conj]; exact hσ.2⟩
    have hlim' := hlim.comp htc
    refine squeeze_zero' (Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ hlim'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have heq : (fun i => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
        (cocycleTwistedAction₂ Y (leafModuleMatrix U) σ (cocycleTwistedAction₂ Y (leafModuleMatrix U) τ v) i - cocycleTwistedAction₂ Y (leafModuleMatrix U) τ v i) -
          cocycleTwistedAction₂ Y (leafModuleMatrix U) τ w i) = cocycleTwistedAction₂ Y (leafModuleMatrix U) τ (F (cj σ)) := by
      rw [hconj σ hσ.1, hF]
      simp only
      rw [chi_inertia_conj]
      have e1 : (fun i => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          (cocycleTwistedAction₂ Y (leafModuleMatrix U) (cj σ) v i - v i) - w i) =
          (fun i => C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
            (cocycleTwistedAction₂ Y (leafModuleMatrix U) (cj σ) v - v) i) - w := rfl
      rw [e1, leafModuleAct_sub D.hY, leafModuleAct_C_mul D.hY, leafModuleAct_sub D.hY,
        inertia_smul_iota_inv]
      rfl
    rw [heq]
    exact (vectorGaussNorm_leafModuleAct_le D.hR D.hY D.hc0 D.hc1 U τ _ (hFm (cj σ))).2

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
