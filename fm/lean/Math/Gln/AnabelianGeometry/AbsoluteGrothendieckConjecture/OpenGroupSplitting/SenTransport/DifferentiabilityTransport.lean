import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.VectorLinearity
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' R R' : ℕ}

theorem senDifferentiable_transport {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'} {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p}
    {M : Fin h → Fin h' → ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hint' : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h'), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act' σ a i‖ ≤ 1)
    (hC : IsConjugationBy p σ0 κ) (hI : IntertwinesAlong₂ p act act' κ M H) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {cc : ℂ_[p]} (hcc : ‖cc‖ = r)
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h')} {H1 H1' : Subgroup (padicInertiaSubgroup p)}
    (hH1' : IsOpen (H1' : Set (padicInertiaSubgroup p)))
    (Φ : Matrix (Fin R') (Fin R) (padicComplexPowerSeries p h')) (hΦ : ∀ i j, Φ i j ∈ tateAlgebraEqualRadius ℂ_[p] h' r)
    (hEq : ∀ τ ∈ H, Φ * ((U τ).map (psh p M)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
        cocycleOverPadicComplex p U' (κ τ) * Φ.map (semilinearSeriesAction₂ p act' (κ τ)))
    {v w : Fin R → padicComplexPowerSeries p h} (hd : hasSenDerivativeAtRadius p act r H1 U v w) :
    hasSenDerivativeAtRadius p act' r H1' U' (Φ.mulVec (semilinearPushforwardVec σ0 M v)) (Φ.mulVec (semilinearPushforwardVec σ0 M w)) := by
  obtain ⟨hv, hw, Hv, hHv, -, hfix, hlim⟩ := hd
  obtain ⟨B, hB0, hB⟩ := eq_bd hr0 Φ hΦ
  obtain ⟨hv', -⟩ := vec_gauss σ0 M hr0 hr1 hv
  obtain ⟨hw', -⟩ := vec_gauss σ0 M hr0 hr1 hw
  have hK : IsOpen (((Hv ⊓ H).comap κ.symm.toMonoidHom : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
    (hHv.inter hI.1).preimage (continuous_symm_of_isConjugationBy hC)
  have hmem : ∀ σ, σ ∈ (Hv ⊓ H).comap κ.symm.toMonoidHom → κ.symm σ ∈ Hv ⊓ H :=
    fun σ hσ => Subgroup.mem_comap.1 hσ
  have hY : isSubstAction (semilinearSeriesAction₂ p act) (fun σ => Matrix.of (openActionMatrixEntry p act σ)) := fun _ _ => rfl
  refine ⟨(hB _ hv').1, (hB _ hw').1, (Hv ⊓ H).comap κ.symm.toMonoidHom ⊓ H1', hK.inter hH1',
    inf_le_right, ?_, ?_⟩
  · intro σ hσ h1
    have hτ := hmem σ hσ.1
    have e : σ = κ (κ.symm σ) := (MulEquiv.apply_symm_apply κ σ).symm
    have hc : inertiaCyclotomicCharVal p (κ.symm σ) = 1 := by rw [← cyclotomicChar_conj hC, ← e]; exact h1
    rw [e, semilinearVectorAction_pushforward hint hint' hC hI Φ hτ.2 (hEq _ hτ.2), hfix _ hτ.1 hc]
  · set S : Set (padicInertiaSubgroup p) := {τ | τ ∈ Hv ∧ inertiaCyclotomicCharVal p τ ≠ 1} with hS
    set S' : Set (padicInertiaSubgroup p) := {σ | σ ∈ (Hv ⊓ H).comap κ.symm.toMonoidHom ⊓ H1' ∧ inertiaCyclotomicCharVal p σ ≠ 1}
      with hS'
    have hk : Tendsto κ.symm (𝓝[S'] 1) (𝓝[S] 1) := by
      have := ((continuous_symm_of_isConjugationBy hC).continuousWithinAt (s := S') (x := 1)).tendsto_nhdsWithin (t := S)
        (fun σ hσ => ⟨(hmem σ hσ.1.1).1, by
          rw [← cyclotomicChar_conj hC, MulEquiv.apply_symm_apply]; exact hσ.2⟩)
      rwa [map_one] at this
    have hlim' := (hlim.comp hk).const_mul B
    rw [mul_zero] at hlim'
    refine squeeze_zero' (Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ hlim'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [Function.comp_apply]
    have hτ := hmem σ hσ.1.1
    have e : σ = κ (κ.symm σ) := (MulEquiv.apply_symm_apply κ σ).symm
    have hm : ∀ i, semilinearVectorAction₂ p act U (κ.symm σ) v i ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
      intro i
      rw [← hcc] at hv hr0 hr1 ⊢
      exact cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY hr0 hr1 U _ v hv i
    have hgm : ∀ i, (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (κ.symm σ) - 1))⁻¹ *
        (semilinearVectorAction₂ p act U (κ.symm σ) v i - v i) - w i) i ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i =>
      Subring.sub_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (Subring.sub_mem _ (hm i) (hv i))) (hw i)
    obtain ⟨hgm', hgn⟩ := vec_gauss σ0 M hr0 hr1 hgm
    refine le_trans (le_of_eq ?_) ((hB _ hgm').2.trans (mul_le_mul_of_nonneg_left hgn hB0))
    rw [vec_lin]
    conv_lhs => rw [e, cyclotomicChar_conj hC, semilinearVectorAction_pushforward hint hint' hC hI Φ hτ.2 (hEq _ hτ.2)]
    congr 1
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
