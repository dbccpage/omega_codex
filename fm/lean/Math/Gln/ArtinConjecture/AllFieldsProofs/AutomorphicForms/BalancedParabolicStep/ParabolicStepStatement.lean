import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.LeviOccurrenceStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.BalancedLeviStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.KoszulComparisonStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.DegreeCountStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def BalancedParabolicStepStatement : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (a b : ℕ), 0 < a → 0 < b →
    BalancedEigensystemUpperBound E a ∅ → ∀ σ' : Finset ℕ, BalancedEigensystemUpperBound E b σ' → BalancedEigensystemUpperBound E (a + b) (insert a (σ'.image (a + ·)))

def CoreB2 : Prop := OccurrenceOnLeviFactors → BalancedLeviFactors → KosGlue → ArJ → ConjugateEmbeddingCountSum → BalancedParabolicStepStatement

end ArtinAllFieldsProofs.P3_11
