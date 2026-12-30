import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.WeightInequality
set_option autoImplicit false
set_option maxSynthPendingDepth 3

theorem ArtinAllFieldsProofs.Z.G.wtUniqueAll_holds : ArtinAllFieldsProofs.Z.G.WtUniqueAll := by
  unfold ArtinAllFieldsProofs.Z.G.WtUniqueAll
  intro p _
  unfold ArtinAllFieldsProofs.Z.G.WtUnique
  intro ι K _ _ S χ k k' hk hk'
  exact funext fun σ => le_antisymm (ArtinAllFieldsLemmas.HeckeWeightUniqueness.weight_le hk hk' σ)
    (ArtinAllFieldsLemmas.HeckeWeightUniqueness.weight_le hk' hk σ)
