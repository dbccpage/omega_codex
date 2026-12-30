import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivarianceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eq_main : SenCommutesEquivariantMap p := by
  intro _ d e act c up hHT R R' H0 H1 H0' H1' H U U' T0 T0' n1 n1' c1 c1' hS hS' n Φ hΦ hH hEq th u hL
  have hrad : torsionPointRadius p n ∈ admissibleNormRadii ℂ_[p] p := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ n
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  set r := torsionPointRadius p n with hr
  set E := senDerivation₂ p d e c th with hE
  have hP := (hS.2.2.2.2.2 th u hL).2 n
  have hP' := (hS'.2.2.2.2.2 th u hL).2 n
  have hEm := (log_derivation_E_bounded_derivation hHT hL hr0 hr1).1
  have hEa : ∀ f f', E (f + f') = E f + E f' := senOperatorE_map_add
  have hEmul : ∀ f f', E (f * f') = E f * f' + f * E f' := senOperatorE_mul
  obtain ⟨B, hB0, hB⟩ := eq_bd hr0 Φ hΦ
  have hact : ∀ σ ∈ H, ∀ v, semilinearVectorAction₂ p act U' σ (Φ.mulVec v) = Φ.mulVec (semilinearVectorAction₂ p act U σ v) := by
    intro σ hσ v
    unfold semilinearVectorAction₂
    rw [Matrix.mulVec_mulVec, hEq σ hσ, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, action_eq_powerSeriesActionRingHom, map_sum, map_mul]
  have hY : isSubstAction (semilinearSeriesAction₂ p act) (fun σ => Matrix.of (openActionMatrixEntry p act σ)) := fun _ _ => rfl
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ_[p], ‖cc‖ = r := hrad.2.2
  have hdiff : ∀ v w, hasSenDerivativeAtRadius p act r H1 U v w →
      hasSenDerivativeAtRadius p act r H1' U' (Φ.mulVec v) (Φ.mulVec w) := by
    rintro v w ⟨hv, hw, Hv, hHv, -, hfix, hlim⟩
    refine ⟨(hB v hv).1, (hB w hw).1, Hv ⊓ H ⊓ H1', (hHv.inter hH).inter hS'.1, inf_le_right,
      fun σ hσ h1 => by rw [hact σ hσ.1.2, hfix σ hσ.1.1 h1], ?_⟩
    have hlim' := (hlim.mono_left (nhdsWithin_mono (1 : padicInertiaSubgroup p)
      (show {σ | σ ∈ Hv ⊓ H ⊓ H1' ∧ inertiaCyclotomicCharVal p σ ≠ 1} ⊆ {σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1} from
        fun σ hσ => ⟨hσ.1.1.1, hσ.2⟩))).const_mul B
    rw [mul_zero] at hlim'
    refine squeeze_zero' (Eventually.of_forall fun σ => vectorGaussNorm_nonneg₂ _) ?_ hlim'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hm : ∀ i, semilinearVectorAction₂ p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := by
      intro i
      rw [← hcc] at hv hr0 hr1 ⊢
      exact cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY hr0 hr1 U σ v hv i
    have e1 : (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
        (semilinearVectorAction₂ p act U' σ (Φ.mulVec v) i - Φ.mulVec v i) - Φ.mulVec w i) =
        Φ.mulVec (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          (semilinearVectorAction₂ p act U σ v i - v i) - w i) := by
      rw [hact σ hσ.1.1.2]
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    exact (hB _ fun i => Subring.sub_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _)
      (Subring.sub_mem _ (hm i) (hv i))) (hw i)).2
  refine sub_eq_zero.mp (eq_dens hr0 _ (fun i j => ?_) (fun v => ∃ w, hasSenDerivativeAtRadius p act r H1 U v w)
    ?_ hP.2)
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    exact Subring.sub_mem _ (Subring.add_mem _ (hEm _ (hΦ i j)) (Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (hS'.2.2.1 _ hrad i k) (hΦ k j))) (Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (hΦ i k) (hS.2.2.1 _ hrad k j))
  · rintro v ⟨w, hd⟩
    refine ⟨hd.1, ?_⟩
    have h1 := hP.1 v w hd
    have h2 := hP'.1 _ _ (hdiff v w hd)
    have h3 : ∀ i, E (Φ.mulVec v i) = (Φ.map E).mulVec v i + Φ.mulVec (fun j => E (v j)) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [show E (∑ k, Φ i k * v k) = (AddMonoidHom.mk' E hEa) (∑ k, Φ i k * v k) from rfl, map_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hEmul _ _
    have h4 : w = (fun j => E (v j)) + T0.mulVec v := h1
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    funext i
    have h5 : Φ.mulVec w i = E (Φ.mulVec v i) + T0'.mulVec (Φ.mulVec v) i := congrFun h2 i
    rw [h3, h4, Matrix.mulVec_add, Pi.add_apply] at h5
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    linear_combination -h5

theorem eq_uniq : Uniqueness₂ p := by
  intro hp d e act c up hHT R H0 H1 H0' H1' H U U' T0 T0' n1 n1' c1 c1' hS hS' hH hU
  obtain ⟨th, u, hL⟩ := hS.2.2.2.2.1
  have h := eq_main p hp d e act c up hHT R R H0 H1 H0' H1' H U U' T0 T0' n1 n1' c1 c1' hS hS' 0 1
    (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _) hH
    (fun σ hσ => by
      have : (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))).map (semilinearSeriesAction₂ p act σ) = 1 :=
        Matrix.map_one _ (by rw [action_eq_powerSeriesActionRingHom, map_zero]) (by rw [action_eq_powerSeriesActionRingHom, map_one])
      rw [this, Matrix.one_mul, Matrix.mul_one, cocycleOverPadicComplex, cocycleOverPadicComplex, hU σ hσ]) th u hL
  have h0 : (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))).map (senDerivation₂ p d e c th) = 0 := by
    ext i j : 2
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp [senDerivation₂]
  rw [h0, zero_add, Matrix.mul_one, Matrix.one_mul] at h
  exact h.symm
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
