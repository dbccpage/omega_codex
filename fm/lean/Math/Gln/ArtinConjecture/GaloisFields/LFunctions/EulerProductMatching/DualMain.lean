import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.DualCore
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalRankBound
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.FamilyConductorBounds.entMatchL3_holds : ArtinGalois.FamilyConductorBounds.EntMatchL3 := by
  unfold ArtinGalois.FamilyConductorBounds.EntMatchL3 ArtinGalois.FamilyConductorBounds.EntMatchL2
  intro hBC hNP htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hBF hd a ε r hL
  obtain ⟨g, hg, hgn, hgae⟩ := (ArtinGalois.InducedDatumApproximation.tw_holds K).2.1 T.B T.sph
  refine ⟨g, hg, hgn, hgae, ?_⟩
  obtain ⟨e₁, he⟩ := hBC htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 hNP k k' L K hS T Tw hBF hd
  refine ⟨e₁, fun e he1 t ht => ?_⟩
  obtain ⟨SK, hU, hyp188, hex⟩ := he e he1 t ht
  have htemp : ∀ w, ∀ z ∈ t w, ‖z‖ = 1 := htemperedMember k Tw e t ht.1
  obtain ⟨m, c, η, SKp, hinj, h1, hp, Φ, hΦ, h2⟩ := ArtinGaloisProofs.entMatchL.coreL (hS.le1.trans hS.le2) hL hMain.llc hMain.comp
    hMain.compTw hMS hNP Tw.toTower T.Sig T.B T.sph g hg hgn hgae T.ramB t htemp SK hU hex
  exact ⟨SK, m, c, η, SKp, hinj, hyp188, h1, hp, Φ, hΦ, h2⟩
