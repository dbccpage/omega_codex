import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.IdentityTheoremConjugates
set_option autoImplicit false
namespace ArtinGalois.PadicLogIdentityTheorem
def CosetIdentityOfPadicLogPow : Prop := (∀ (q : ℕ) [Fact q.Prime], @IdentityTheoremCosetConjugates q _ ∧ @PadicLogMulPrincipalUnits q _ ∧ @PadicLogPow q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) → ArtinGalois.DeRhamFamilies.DeRhamFamilyPropositionB
def ZeroLocusIdentityOfPadicLogPow : Prop := (∀ (q : ℕ) [Fact q.Prime], @IdentityTheoremSubsetConjugates q _ ∧ @PadicLogMulPrincipalUnits q _ ∧ @PadicLogPow q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) →
  ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamExtensionStatements.ZeroLocusCosetIdentity q _
end ArtinGalois.PadicLogIdentityTheorem
