import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.EvaluationContinuityRank
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.MeanContinuityFromWeyl
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalContinuationWithRank.evCont9c_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalContinuationWithRank.EvCont9c := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalContinuationWithRank.EvCont9c
  intro hPC hSU hSp hB _
  exact ArtinGaloisProofs.EigenvalueContinuity.ev_of hPC hSU hSp hB
