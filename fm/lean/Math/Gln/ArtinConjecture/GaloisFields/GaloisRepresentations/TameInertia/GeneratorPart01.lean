import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuityTransfer

set_option autoImplicit false
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section

theorem ArtinGaloisProofs.EtaPartContinuity.tauJ_holds : ArtinGaloisProofs.EtaPartContinuity.LevelCocyclesOfTameConjugacy := by
  unfold ArtinGaloisProofs.EtaPartContinuity.LevelCocyclesOfTameConjugacy ArtinGaloisProofs.EtaPartContinuity.LevelCocyclesLosTransfer
  intro hT hL C hC p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hd hE
  obtain ⟨E1, h1, H1⟩ := hT C hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 hd hE
  obtain ⟨E2, h2, H2⟩ := hL C hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 hd hE
  haveI := h1
  haveI := h2
  refine ⟨E1 ⊔ E2, IntermediateField.finiteDimensional_sup E1 E2, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hS hAt d11 Q hP hOk hF A _ _ _ hJ d hd' ρ ρ' hρ hρ' η hη0 hηm hη X hX
  exact H2 d10 S x₀ x₁ r₀ r₁ (le_trans le_sup_right hS) hAt d11 Q hP hOk hF A hJ d hd' ρ ρ' hρ hρ' η hη0 hηm hη X hX
    (H1 d10 S x₀ x₁ r₀ r₁ (le_trans le_sup_left hS) hAt d11 Q hP hOk hF A hJ d hd' ρ ρ' hρ hρ' η hη0 hηm hη X hX)
