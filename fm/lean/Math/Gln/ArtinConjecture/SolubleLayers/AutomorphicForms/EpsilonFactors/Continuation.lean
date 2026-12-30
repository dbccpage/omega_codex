import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.AnalyticContinuation
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.GammaHolomorphy
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.RootLowerBound
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.EvaluationContinuityRank
namespace ArtinSoluble.X.L7.Ct
open ArtinGalois.AutomorphicHeckeAnalysis
theorem Cont9_holds (t : ArtinGalois.AutomorphicAnalyticInputs.Tree) (bd : FamilyMeanLocalValue.RootBd) (ev : LocalContinuationWithRank.EvCont9c) (pf : Lf.LocalMeanWithTestPolynomial) (su : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU)
    (sp : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) (b : ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual) (pg : LocalMeanUniquenessFixedData.ParGen) (gu : UnramifiedGammaFactor.GamUnr2) (tg : UnramifiedEpsilonTempered.TemperedIsGeneric) (rp : FamilyMeanLocalValue.RootsPt) :
    FamilyMeanLocalValue.StandardSystemMeanContinuation := ArtinSoluble.X.L7.continuation_of_gamma_holomorphic bd (RootLoR_holds t) (ev pf su sp b bd) (gamHol pg gu tg rp bd b)
end ArtinSoluble.X.L7.Ct
