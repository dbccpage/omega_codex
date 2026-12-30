import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.JetMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PullbackJets.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Derivation

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section

theorem pullbackDerivationCompat_of_log_identity {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} (hHT : openActionHodgeTateData p d e act c up)
    (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hLog : isLogHodgeTateDecomposition p d e c up th u) :
    pullbackDerivationCompat O Y th where
  add := iwasawaPullbackCp_add O Y
  mul := iwasawaPullbackCp_mul O Y
  map_C := iwasawaPullbackCp_C O Y
  map_X := fun i => iwasawaPullbackCp_X O Y i
  gauss := fun hr0 hr1 _ hf => gaussNorm_iwasawaPullbackCp_le O Y hr0 hr1 hf
  E := iwasawaPullbackCp_derivation hHT O Y hLog
  E_mem := fun hr0 hr1 f hf => (log_derivation_E_bounded_derivation hHT hLog hr0 hr1).1 f hf

theorem jets_on_leaf_over_base : jetsOnLeafOverBase := by
  intro p _ hp3 d e act c up F S O L Y hHT _hW _hD R H0 H1 U T0 n1 c' hGal hSen
  exact exists_level_of_senOperator_of_pullbackCompat jetEigenvectorsAtTorsionPoint_holds hp3 O Y hHT R H0 H1 U T0 n1 c' hGal hSen
    (fun _ _ hLog => pullbackDerivationCompat_of_log_identity hHT O Y hLog)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
