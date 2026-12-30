import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.OuterProductStatements
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.OuterProductComponents
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsLemmas.CocycleFamilies

theorem xProd_holds : ArtinAllFieldsProofs.P3_11.OuterProductCohomologyModel := by
  unfold ArtinAllFieldsProofs.P3_11.OuterProductCohomologyModel
  intro T T' 𝒢 𝒢' Γ Γ' δ δ' _ _ _ _ _ _ _ _ _ _ _ _ K K' ι ι' W₁ W₂ W₁₂ b a q hW
  refine ⟨groupCohomology (repY K' ι' W₂) q, inferInstance, inferInstance,
    AddEquiv.ofBijective (toFun₀ K K' ι ι' W₁ W₂ W₁₂ hW b q) (toFun₀_bij K K' ι ι' W₁ W₂ W₁₂ hW b q),
    fun γ x g r => ?_, fun f t hf x => funext fun g => funext fun r => ?_⟩
  · exact comp_conj K K' ι ι' W₁ W₂ W₁₂ hW b q γ g r x
  · exact comp_smul K K' ι ι' W₁ W₂ W₁₂ hW b q a f t hf g r x

end ArtinAllFieldsProofs.P3_11
