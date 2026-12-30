import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.RestrictedSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.DerivationPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

theorem pullC_gauss' (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) :
    leafPullbackCp O Y f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (leafPullbackCp O Y f) ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f := by
  obtain ⟨hm, hg⟩ := map_tate O.io O.io_norm hf
  obtain ⟨hs, hsg⟩ := subst_tate (leafBasisSubOne_const O Y) (leafBasisSubOne_int O Y) hr0 hr1 hm
  rw [pullC_eq]
  exact ⟨hs, hsg.trans hg.le⟩

theorem pullC_gauss (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) :
    leafPullbackCp O Y f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (leafPullbackCp O Y f) ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
  exact pullC_gauss' O Y hr0 hr.2.1 hf

theorem leafPullback_mem_integralPowerSeries (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    leafPullback₂ O Y f ∈ S.integralPowerSeries := by
  intro I
  unfold leafPullback₂
  refine norm_coeff_subst_le_one (leafBasisSubOne_const O Y) (leafBasisSubOne_int O Y) (fun J => ?_) I
  rw [MvPowerSeries.coeff_map, O.ι_eq, O.io_norm, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact PadicInt.norm_le_one _

theorem pullC_act (hHT : isHodgeTateDatum p d e act c up) (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicComplexPowerSeries p (d + 1 + e)) :
    Y.act σ (leafPullbackCp O Y f) = leafPullbackCp O Y (inertiaPowerSeriesAction p act (O.res σ) f) :=
  act_pullC_aux hHT O Y σ f

theorem act_leafPullback (hHT : isHodgeTateDatum p d e act c up) (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    Y.act σ (leafPullback₂ O Y f) = leafPullback₂ O Y (latticeActionSubst p act (O.res σ) f) :=
  act_pull_aux hHT O Y σ f

theorem pullC_th (hHT : isHodgeTateDatum p d e act c up) (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hLog : isLogHodgeTateDecomposition p d e c up th u) :
    (∀ j, leafPullbackCp O Y (th j) = C (S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j)) * Y.sF) ∧
      ∀ l, leafPullbackCp O Y (u l) = Y.uF (Fin.cast O.he.symm l) :=
  th_pull hHT O Y hLog

theorem pullC_E (hHT : isHodgeTateDatum p d e act c up) (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hLog : isLogHodgeTateDecomposition p d e c up th u) (f : padicComplexPowerSeries p (d + 1 + e)) :
    leafPullbackCp O Y (senDerivation₂ p d e c th f) = Y.sF * Y.ds (leafPullbackCp O Y f) :=
  leafPullbackCp_senDerivation hHT O Y hLog f

end

end AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃
