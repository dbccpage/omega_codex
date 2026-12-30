import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ParabolicStepStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.GradedInduction
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def BalancedStepOfParabolic : Prop := BalancedParabolicStepStatement → BalancedInductionStep

def BalancedStepOfKostant : Prop :=
  AutomorphicCohomology.CohIso → AutomorphicCohomology.ModuleLyingOver₂ → PolResG → GradedProductAnnihilation → LeviStructureExists → GradedLeviReduction → ModEx → AlgRepSumOuterTensor → LeviProductOccurrence → BalancedLeviFactors → KosGlue → ArJ → ConjugateEmbeddingCountSum →
    CoreB1 → CoreB2 → BalancedStepOfParabolic → BalancedInductionStep

end ArtinAllFieldsProofs.P3_11
