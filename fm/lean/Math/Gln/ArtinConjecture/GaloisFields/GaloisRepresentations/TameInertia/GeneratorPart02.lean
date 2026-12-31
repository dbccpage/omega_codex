import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuityTransfer

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
noncomputable section

theorem ArtinGaloisProofs.EtaPartContinuity.tauU_holds : ArtinGaloisProofs.EtaPartContinuity.TameConjugacyOfAgreement := by
  unfold ArtinGaloisProofs.EtaPartContinuity.TameConjugacyOfAgreement ArtinGaloisProofs.EtaPartContinuity.TauConj
  intro hT C _ p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 _ _
  refine ⟨⊥, inferInstance, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ _ hAt d11 Q hQ hOk hF A _ _ _ hJ d hd ρ ρ' h h' η h0 hm hk X hX i
  exact hT p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQ hOk hF A hJ d hd ρ ρ' h h' η h0 hm hk X hX X
    (fun a b => by simp) i
