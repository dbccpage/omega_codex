import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EntireBoundedConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.DifferentRanks
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
set_option autoImplicit false
open NumberField
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.EntirenessBoundedConductor

theorem ArtinGalois.EntirenessBoundedConductor.entireRankOfTwistConductor_holds : ArtinGalois.EntirenessBoundedConductor.EntireRankOfTwistConductor := by
  unfold ArtinGalois.EntirenessBoundedConductor.EntireRankOfTwistConductor ArtinGalois.EntirenessBoundedConductor.EntRankW
  intro hM hTC hT hMain hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hB hd a ε r hL c
  obtain ⟨e₁, he⟩ := hM ⟨hT, hMain, hGW, hMS, hCT, hE2, hA12⟩ k k' L K hS T Tw hB hd (c + 1)
  refine ⟨e₁, fun e he' t ht SK hsph hbc => ?_⟩
  let _ := ArtinGalois.alg (hS.le1.trans hS.le2)
  intro j g hg hgn hcond y hTw
  by_cases hn : (SK.f j).n = g.n
  · obtain ⟨w, hw⟩ := Tw.ne
    obtain ⟨u, hu⟩ := ArtinGaloisProofs.e_e51.exists_over (K := K) w
    have hw' : u.under (𝓞 k) ∈ Tw.Sd := hu ▸ hw
    obtain ⟨U, hU⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter (SK.f j).pos (SK.f j).φ (SK.f j).cusp (hsph j) r u
    obtain ⟨U', hU'⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter g.pos g.φ g.cusp hg r u
    have h1 := he e he' t ht SK hsph hbc a ε r hL u hw' j U hU
    have h2 := hcond u hw' U' hU'
    have h3 := hTC a ε r hL K (SK.f j) g (hsph j) hg y hTw u U U' hU hU'
    omega
  · exact ArtinGaloisProofs.entRank.not_tw (SK.f j) g hg hn y hTw
