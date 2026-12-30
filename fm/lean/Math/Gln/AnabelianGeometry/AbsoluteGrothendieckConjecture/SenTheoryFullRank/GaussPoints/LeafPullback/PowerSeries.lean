import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.RestrictedSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.ActionCommutes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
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

theorem gaussNorm_openImagePadicComplexPullback_le (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) :
    openImagePadicComplexPullback O Y f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (openImagePadicComplexPullback O Y f) ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f := by
  obtain ⟨hm, hg⟩ := map_tate O.io O.io_norm hf
  obtain ⟨hs, hsg⟩ := subst_tate (openImageBasisSubOne_const O Y) (openImageBasisSubOne_int O Y) hr0 hr1 hm
  rw [openImagePadicComplexPullback_eq_subst]
  exact ⟨hs, hsg.trans hg.le⟩

theorem openImagePadicComplexPullback_mem_and_gaussNorm_le (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) :
    openImagePadicComplexPullback O Y f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (openImagePadicComplexPullback O Y f) ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
  exact gaussNorm_openImagePadicComplexPullback_le O Y hr0 hr.2.1 hf

theorem openImagePadicIntPullback_mem_integralPowerSeries (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    openImagePadicIntPullback O Y f ∈ S.integralPowerSeries := by
  intro I
  unfold openImagePadicIntPullback
  refine norm_coeff_subst_le_one (openImageBasisSubOne_const O Y) (openImageBasisSubOne_int O Y) (fun J => ?_) I
  rw [MvPowerSeries.coeff_map, O.ι_eq, O.io_norm, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact PadicInt.norm_le_one _

theorem act_openImagePadicComplexPullback (hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicComplexPowerSeries p (d + 1 + e)) :
    Y.act σ (openImagePadicComplexPullback O Y f) = openImagePadicComplexPullback O Y (inertiaPowerSeriesAction p act (O.res σ) f) :=
  act_openImagePadicComplexPullback_aux hHT O Y σ f

theorem act_openImagePadicIntPullback (hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    (σ : G) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    Y.act σ (openImagePadicIntPullback O Y f) = openImagePadicIntPullback O Y (latticeActionSubst p act (O.res σ) f) :=
  act_openImagePadicIntPullback_aux hHT O Y σ f

theorem openImagePadicComplexPullback_lieCoords (hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hLog : isLogHodgeTateDecomposition p d e c up th u) :
    (∀ j, openImagePadicComplexPullback O Y (th j) = C (S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j)) * Y.sF) ∧
      ∀ l, openImagePadicComplexPullback O Y (u l) = Y.uF (Fin.cast O.he.symm l) :=
  openImagePadicComplexPullback_lieCoords_aux hHT O Y hLog

theorem openImagePadicComplexPullback_eulerOperator (hHT : isHodgeTateDatum p d e act c up) (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hLog : isLogHodgeTateDecomposition p d e c up th u) (f : padicComplexPowerSeries p (d + 1 + e)) :
    openImagePadicComplexPullback O Y (senDerivation₂ p d e c th f) = Y.sF * Y.ds (openImagePadicComplexPullback O Y f) :=
  openImagePadicComplexPullback_eulerOperator_aux hHT O Y hLog f

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
