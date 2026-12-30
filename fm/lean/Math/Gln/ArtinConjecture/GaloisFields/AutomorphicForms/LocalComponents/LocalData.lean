import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.LanglandsLambdaInert
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces ArtinGalois.PW ArtinGalois.AW.Places

theorem ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.dataX3_holds : ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.DataX3 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.DataX3
  intro hR
  refine ⟨ArtinGaloisProofs.l3b.llc.2.2.1, ?_⟩
  intro hT hC k _ _ g v r' St Sg x hX a ε rr hL
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨σ₁, h1, g1, e1⟩ := ArtinGaloisProofs.LocalParameterDataExistence.core hT hC hR (g.Qs v h).w r' St Sg x hX a ε rr hL
    obtain ⟨σb, hb, gb, eb⟩ := ArtinGaloisProofs.LocalParameterDataExistence.core hT hC hR (ArtinGalois.PW.conjOf (g.Qs v h).w) r' St Sg x hX a ε rr hL
    obtain ⟨ω₁, c1⟩ := ArtinGaloisProofs.a5_cc.cc_of σ₁
    obtain ⟨ω₂, c2⟩ := ArtinGaloisProofs.a5_cc.cc_of (ArtinGaloisProofs.ConjugateCompletionIso.tr (g.Qs v h).w σb)
    exact ⟨σ₁, ArtinGaloisProofs.ConjugateCompletionIso.tr (g.Qs v h).w σb, σb, ω₁, ω₂, h1, hb,
      ArtinGaloisProofs.ConjugateCompletionIso.trp_self_tr _ σb, g1, gb, ArtinGaloisProofs.ConjugateCompletionIso.tr_generic _ σb gb, e1,
      ArtinGaloisProofs.ConjugateCompletionIso.exponentBound_transport hT.llc _ σb eb, c1, c2⟩
  · obtain ⟨σ', h1, g1, e1⟩ := ArtinGaloisProofs.LocalParameterDataExistence.core hT hC hR (g.Qi v h).w r' St Sg x hX a ε rr hL
    obtain ⟨lam, hlam⟩ := ArtinGaloisProofs.LocalParameterDataExistence.lam_ex hT.llc (g.Qi v h) ε
    obtain ⟨ωP, cP⟩ := ArtinGaloisProofs.a5_cc.cc_of σ'
    exact ⟨lam, σ', ωP, hlam, ArtinGaloisProofs.a5_x3.lam_ne _ hL hlam, h1, g1, e1, cP⟩
