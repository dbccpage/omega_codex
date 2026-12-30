import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.IrreducibleDecomposition.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem constituentSpanning_holds : ConstituentSpanning :=
  fun k _ _ n unr so _ M _ w₁ hc h₁ m θ _ _ hM hθ hθ' => ArtinAllFieldsProofs.IrreducibleComponentSpan.span_levelCharacterVectors k n unr so M w₁ hc h₁ m θ hM hθ hθ'

end ArtinAllFieldsProofs.EligibleFormCount.Count
