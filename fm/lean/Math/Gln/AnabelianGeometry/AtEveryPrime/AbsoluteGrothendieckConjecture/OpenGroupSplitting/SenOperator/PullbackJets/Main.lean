import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PullbackJets.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.Eigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PullbackJets.Eigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Statement


namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section

theorem jets_on_leaf_over_base_atEveryPrime : jetsOnLeafOverBaseAtEveryPrime := by
  intro p _ hp3 d e act c up F S O L Y hHT _hW _hD R H0 H1 U T0 n1 c' hGal hSen
  exact exists_level_of_senOperator_of_pullbackCompat_atEveryPrime jetEigenvectorsAtTorsionPoint_holds_atEveryPrime hp3 O Y hHT R H0 H1 U T0 n1 c' hGal hSen
    (fun _ _ hLog => pullbackDerivationCompat_of_log_identity hHT O Y hLog)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
