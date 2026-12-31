import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.PowerSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.ChainRule

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

theorem gaussNorm_iwasawaPullbackCp_le (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) :
    iwasawaPullbackCp O Y f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (iwasawaPullbackCp O Y f) ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f := by
  obtain ⟨hm, hg⟩ := map_tate O.io O.io_norm hf
  obtain ⟨hs, hsg⟩ := subst_tate (basisElementSubOne₂_const O Y) (basisElementSubOne₂_int O Y) hr0 hr1 hm
  rw [iwasawaPullbackCp_eq_subst_map]
  exact ⟨hs, hsg.trans hg.le⟩

theorem iwasawaPullbackCp_mem_and_gaussNorm_le (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) :
    iwasawaPullbackCp O Y f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (iwasawaPullbackCp O Y f) ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
  exact gaussNorm_iwasawaPullbackCp_le O Y hr0 hr.2.1 hf

theorem iwasawaPullback_mem_integralPowerSeries (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    iwasawaPullback O Y f ∈ S.integralPowerSeries := by
  intro I
  unfold iwasawaPullback
  refine norm_coeff_subst_le_one (basisElementSubOne₂_const O Y) (basisElementSubOne₂_int O Y) (fun J => ?_) I
  rw [MvPowerSeries.coeff_map, O.ι_eq, O.io_norm, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact PadicInt.norm_le_one _

theorem iwasawaPullbackCp_equivariant (hHT : openActionHodgeTateData p d e act c up) (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicComplexPowerSeries p (d + 1 + e)) :
    Y.act σ (iwasawaPullbackCp O Y f) = iwasawaPullbackCp O Y (semilinearSeriesAction₂ p act (O.res σ) f) :=
  act_iwasawaPullbackCp hHT O Y σ f

theorem iwasawaPullback_equivariant (hHT : openActionHodgeTateData p d e act c up) (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    Y.act σ (iwasawaPullback O Y f) = iwasawaPullback O Y (openActionSubst p act (O.res σ) f) :=
  act_iwasawaPullback hHT O Y σ f

theorem iwasawaPullbackCp_derivation (hHT : openActionHodgeTateData p d e act c up) (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hLog : isLogHodgeTateDecomposition p d e c up th u) (f : padicComplexPowerSeries p (d + 1 + e)) :
    iwasawaPullbackCp O Y (senDerivation₂ p d e c th f) = Y.sF * Y.ds (iwasawaPullbackCp O Y f) :=
  iwasawaPullbackCp_derivation_chain_rule hHT O Y hLog f

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
