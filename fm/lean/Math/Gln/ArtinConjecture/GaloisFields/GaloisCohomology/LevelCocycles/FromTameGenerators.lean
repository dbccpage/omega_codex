import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LosTransfer

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section

theorem ArtinGaloisProofs.TameLevelCocycles.levelOfTauJ_holds : ArtinGaloisProofs.TameLevelCocycles.LevelOfTauJ := by
  unfold ArtinGaloisProofs.TameLevelCocycles.LevelOfTauJ
  intro hT hL
  unfold ArtinGaloisProofs.EtaPartContinuity.LevelOfTau
  intro C hC p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hc he
  obtain ⟨E₀, hE, h⟩ := hL C hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 hc he
  refine ⟨E₀, hE, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hle hat d11 Q hQ auxDataAdmissible hfull A _ _ _ hjet d hd ρ ρ' hρ hρ' η hη0 hηm hηk X hX htau z hz ε hε
  obtain ⟨Xf, i1, i2, a, π, hk, hadd, h1, hact, ha, exists_place_above₆, w, hw, hlim⟩ :=
    h d10 S x₀ x₁ r₀ r₁ hle hat d11 Q hQ auxDataAdmissible hfull A hjet d hd ρ ρ' hρ hρ' η hη0 hηm hηk X hX htau z hz ε hε
  refine ⟨Xf, i1, i2, a, π, ha, exists_place_above₆, w, ?_, hlim⟩
  filter_upwards [hw] with n hn
  exact ⟨hn.1, hT p d9.F (Q n) n Xf a (w n) (auxDataAdmissible n) hk hadd h1 hact ha hn.1 hn.2.1 hn.2.2.1, hn.2.2.2⟩
