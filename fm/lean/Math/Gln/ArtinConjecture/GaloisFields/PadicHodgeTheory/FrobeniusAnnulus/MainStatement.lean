import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Circle
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CharacterRestatement
set_option autoImplicit false
namespace ArtinGalois.FrobeniusAnnulusCircle
def DeRhamCharacterOfFrobeniusAnnulus : Prop :=
  (∀ (q : ℕ) [Fact q.Prime], @Circ178 q _ ∧ @Open178 q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _ ∧ @ArtinGalois.TateSenFontaineInputs.FundamentalExactSequenceAlgebraic q _ ∧ @ArtinGalois.DeRhamExtensionStatements.FamFibreM q _) →
  ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular ∧ ∀ (q : ℕ) [Fact q.Prime], ArtinSoluble.P.CharacterPadicPeriodRestatement q
end ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.PadicHodgeTateDualityStatements
def Circ178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.FrobeniusAnnulusCircle.Circ178 q _
def Open178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.FrobeniusAnnulusCircle.Open178 q _
end ArtinGalois.PadicHodgeTateDualityStatements
