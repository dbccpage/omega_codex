import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.Core
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.InducedOftenGood.entMatchB_holds : ArtinGalois.InducedOftenGood.EntMatchB := by
  unfold ArtinGalois.InducedOftenGood.EntMatchB ArtinGalois.InducedOftenGood.EntMatchE ArtinGalois.InducedOftenGood.EntMatchT ArtinGalois.EntirenessBoundedConductor.EntMatch
  intro hBC hNP htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hBF hd a ε r hL
  obtain ⟨e₁, he⟩ := hBC htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 hNP k k' L K hS T Tw hBF hd
  refine ⟨e₁, fun e he1 t ht => ?_⟩
  obtain ⟨SK, hU, hyp188, hex⟩ := he e he1 t ht
  have htemp : ∀ w, ∀ z ∈ t w, ‖z‖ = 1 := htemperedMember k Tw e t ht.1
  obtain ⟨m, c, g, η, SKp, h1, Φ, hΦ, h2⟩ := ArtinGaloisProofs.entMatch.core (hS.le1.trans hS.le2) hL hMain.llc hMain.comp
    hMain.compTw hMS hNP Tw.toTower T.Sig T.B T.sph T.ramB t htemp SK hU hex
  exact ⟨SK, m, c, g, η, SKp, hyp188, h1, Φ, hΦ, h2⟩
