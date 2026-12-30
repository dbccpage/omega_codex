import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.Statement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.LiftingProperty
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function
open scoped Classical Matrix

theorem head_holds : Head := by
  intro p _ O _ _ D A n
  filter_upwards [noObs (D := D) A, far_isLevel (A := A)] with S no lv
  intro 𝔭 hp m hpp
  have le : plainSolutionIdeal O (0 : Exp Empty n) D.K.G S ≤ (sols O n S).comap (plainToLadder O D n) := plainSolutionIdeal_plainToLadder
  have std : Std D (0 : Exp Empty n) D.K.G := ⟨⟨fun a => a.elim, fun a => a.elim, fun a => a.elim⟩, Or.inl rfl⟩
  have := std.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  have : IsCNL (𝒰 O D.K n ⧸ 𝔭) := ArtinAllFields.EF.Smo.isCompleteNoetherianLocal_quotient_of_le m le_rfl hp
  refine ⟨std.isCNL_quotient_plainSolutionIdeal₂, hp, m, le, ?_⟩
  have key := ArtinAllFields.EF.Smo.jacobian_of_lift (B := 𝒰 O D.K n ⧸ 𝔭) (κ := FractionRing (𝒰 O D.K n ⧸ 𝔭))
    (g := Ideal.quotientMap (sols O n S) (plainToLadder O D n).toRingHom le) (res_onto S le) (Ideal.Quotient.factor_surjective m)
    (fun Λ R _ _ _ _ _ j f ε o c sm => lift lv.1 lv.2 no 𝔭 m hpp le Λ R j f ε o c sm)
  rwa [Ideal.Quotient.factor_ker] at key

end ArtinAllFieldsProofs.LiftingAtP
