import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LimitStep

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section

theorem ArtinGaloisProofs.RigidityLimitStep.conjugateInLimitOfTame_holds : ArtinGaloisProofs.RigidityLimitStep.ConjugateInLimitOfTame := by
  unfold ArtinGaloisProofs.RigidityLimitStep.ConjugateInLimitOfTame ArtinGaloisProofs.RigidityModEta.ConjugateInLimit
  intro hT hL hF C _ p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 _ _
  refine ⟨⊥, inferInstance, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ _ hAt d11 Q h1 h2 h3 A _ _ _ hJ d hd ρ ρ' hρ hρ' η hη hη1 hη2 X hX Y hY hc
  exact hL hF p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q h1 h2 h3 A hJ d hd ρ ρ' hρ hρ' η hη hη1 hη2 X hX Y hY hc
    (hT p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q h1 h2 h3 A hJ d hd ρ ρ' hρ hρ' η hη hη1 hη2 X hX Y hY)
