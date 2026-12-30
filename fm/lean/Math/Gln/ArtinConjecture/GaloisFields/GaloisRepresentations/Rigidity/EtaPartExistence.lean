import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.EtaPartUnramified
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuityTransfer
set_option autoImplicit false
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.TrivialOnInertia₂
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section

theorem ArtinGaloisProofs.EtaPartContinuity.ultraContinuityOfEtaContinuous_holds : ArtinGaloisProofs.EtaPartContinuity.UltraContinuityOfEtaContinuous := by
  unfold ArtinGaloisProofs.EtaPartContinuity.UltraContinuityOfEtaContinuous
  intro hC
  unfold ArtinGaloisProofs.RigidityModEta.UltraContinuityTransfer
  intro hFin C hPr p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hCd hEmb
  obtain ⟨E₀, hfd, h⟩ := hC hFin C hPr p d1 d2 d3 d4 d5 d6 d7 d8 d9 hCd hEmb
  refine ⟨E₀, hfd, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQ hOk hFull A _ _ _ hJ d hd ρ ρ' hT hT' η hη0 hηm hηk X hM
  have hz := etaPart_spec_of_modEta hJ d9.F S.δ η hηk X ρ ρ' hM
  refine ⟨zDef S.E d9.F S.δ η X ρ ρ', hz,
    h d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQ hOk hFull A hJ d hd ρ ρ' hT hT' η hη0 hηm hηk X hM _ hz, ?_⟩
  intro P hPm hp u hu g hg
  have hS := ev_not_S (p := p) d9.F d11.gs d11.q d11.dist Q hQ P hp
  obtain ⟨h1, hδ⟩ := rho_fix hT P hPm hS u hu g hg
  obtain ⟨h2, -⟩ := rho_fix hT' P hPm hS u hu g hg
  exact zDef_unr d9.F S.δ η X ρ ρ' g u hg (Subgroup.mem_inf.1 hu).2 h1 h2 hδ
