import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.JetEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.PowerSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmicCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section

theorem openImagePullbackDerivationFacts_of_log_identity {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} (hHT : isHodgeTateDatum p d e act c up)
    (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hLog : isLogHodgeTateDecomposition p d e c up th u) :
    openImagePullbackDerivationFacts O Y th where
  add := openImagePadicComplexPullback_add O Y
  mul := openImagePadicComplexPullback_mul O Y
  map_C := openImagePadicComplexPullback_C O Y
  map_X := fun i => openImagePadicComplexPullback_X O Y i
  gauss := fun hr0 hr1 _ hf => gaussNorm_openImagePadicComplexPullback_le O Y hr0 hr1 hf
  E := openImagePadicComplexPullback_eulerOperator hHT O Y hLog
  E_mem := fun hr0 hr1 f hf => (log_senOperatorE_bounded_derivation hHT hLog hr0 hr1).1 f hf

theorem openImage_jet_eigenvectors : openImageJetEigenvectors := by
  intro p _ hp3 d e act c up F S O L Y hHT _hW _hD R H0 H1 U T0 n1 c' hGal hSen
  exact leaf_jet_condition_of_pullback_derivation torsionJetEigenvectors_holds hp3 O Y hHT R H0 H1 U T0 n1 c' hGal hSen
    (fun _ _ hLog => openImagePullbackDerivationFacts_of_log_identity hHT O Y hLog)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
