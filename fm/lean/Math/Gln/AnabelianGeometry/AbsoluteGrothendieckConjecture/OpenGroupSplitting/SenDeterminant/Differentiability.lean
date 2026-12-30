import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.DeterminantDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LeibnizRule

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem semilinearVectorAction_det (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (V : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (σ : padicInertiaSubgroup p) :
    semilinearVectorAction₂ p act (fun σ => Matrix.of fun _ _ : Fin 1 => (U σ).det) σ (fun _ => V.det) =
      fun _ => (cocycleOverPadicComplex p U σ * V.map (semilinearSeriesAction₂ p act σ)).det := by
  have h1 : ((U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)).det =
      MvPowerSeries.map (rankOneBaseCp p).ι (U σ).det := (RingHom.map_det _ _).symm
  have h2 : (V.map (semilinearSeriesAction₂ p act σ)).det = semilinearSeriesAction₂ p act σ V.det := by
    have e : V.map (semilinearSeriesAction₂ p act σ) = (powerSeriesActionRingHom act σ).mapMatrix V := by
      ext i j
      simp only [Matrix.map_apply, RingHom.mapMatrix_apply, action_eq_powerSeriesActionRingHom]
    rw [e, ← RingHom.map_det, action_eq_powerSeriesActionRingHom]
  funext i
  rw [Matrix.det_mul, cocycleOverPadicComplex, h1, h2]
  simp only [semilinearVectorAction₂, cocycleOverPadicComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
    Matrix.of_apply]

theorem senDifferentiable_det (act : OpenInertiaAction p h) {cc : ℂ_[p]} (hc0 : 0 < ‖cc‖) (hc1 : ‖cc‖ < 1)
    (H1 H1' : Subgroup (padicInertiaSubgroup p)) (hH1' : IsOpen (H1' : Set (padicInertiaSubgroup p)))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (V W : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h))
    (hD : ∀ j, hasSenDerivativeAtRadius p act ‖cc‖ H1 U (fun i => V i j) (fun i => W i j)) :
    hasSenDerivativeAtRadius p act ‖cc‖ H1' (fun σ => Matrix.of fun _ _ : Fin 1 => (U σ).det) (fun _ => V.det)
      (fun _ => ∑ j, (Matrix.updateCol V j (fun i => W i j)).det) := by
  choose hvT hwT Hv hHo _ hfix hlim using hD
  set Hall : Subgroup (padicInertiaSubgroup p) := (⨅ j, Hv j) ⊓ H1' with hHall
  have hoi : IsOpen ((⨅ j, Hv j : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    rw [Subgroup.coe_iInf]
    exact Filter.iInter_mem.2 fun j => (hHo j).mem_nhds (Hv j).one_mem
  have hmem : ∀ σ ∈ Hall, ∀ j, σ ∈ Hv j := fun σ hσ j =>
    Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hσ).1 j
  set L : Filter (padicInertiaSubgroup p) := 𝓝[{σ | σ ∈ Hall ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 with hL
  have hχ : Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) L (𝓝 0) :=
    (AbsoluteGrothendieck.SenOperatorDepthTwo.Core.tendsto_norm_cyclotomic_sub_one_zero (p := p)).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ σ in L, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ using AbsoluteGrothendieck.SenOperatorDepthTwo.Core.iota_cyclotomic_sub_one_ne_zero σ hσ.2
  have hY : isSubstAction (semilinearSeriesAction₂ p act) (fun σ => Matrix.of (openActionMatrixEntry p act σ)) := fun _ _ => rfl
  set M : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h) := fun σ =>
    cocycleOverPadicComplex p U σ * V.map (semilinearSeriesAction₂ p act σ) with hM
  have hMe : ∀ σ i j, M σ i j = semilinearVectorAction₂ p act U σ (fun i => V i j) i := fun _ _ _ => rfl
  have hE : ∀ i j, cyclotomicDiffQuotientTendsto ‖cc‖ L (fun σ => M σ i j) (V i j) (W i j) := by
    intro i j
    refine ⟨fun σ => cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY hc0 hc1 U σ _ (hvT j) i,
      hvT j i, hwT j i, ?_⟩
    refine squeeze_zero (fun σ => polyradiusGaussNorm_nonneg _ _) (fun σ => ?_)
      ((hlim j).mono_left (nhdsWithin_mono _ fun σ hσ => ⟨hmem σ hσ.1 j, hσ.2⟩))
    exact polyradiusGaussNorm_le_vectorGaussNorm₂ (r := ‖cc‖)
      (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (semilinearVectorAction₂ p act U σ (fun i => V i j) i -
        V i j) - W i j) i
  have hDD := differenceQuotientLimit_det hc0 hχ hne M V W hE
  refine ⟨fun _ => det_mem_subring _ V fun i j => hvT j i, fun _ => hDD.2.2.1, Hall,
    hoi.inter hH1', inf_le_right, fun σ hσ h1 => ?_, ?_⟩
  · rw [semilinearVectorAction_det]
    funext _
    congr 1
    refine Matrix.ext fun i j => ?_
    exact congrFun (hfix j σ (hmem σ hσ j) h1) i
  · refine hDD.2.2.2.congr fun σ => ?_
    simp only [semilinearVectorAction_det]
    exact (vectorGaussNorm_fin_one _).symm

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
