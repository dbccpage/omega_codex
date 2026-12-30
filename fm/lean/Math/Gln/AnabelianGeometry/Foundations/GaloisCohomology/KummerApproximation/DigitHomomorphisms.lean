import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.DigitPolynomials
import Gln.AnabelianGeometry.Foundations.Statements.TwistedDigitSums.KernelSeparability

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def HeckeCharactersOfDigits : Prop :=
  TwistedDigitSums.DigitSumSeparability → NoE fun p l _ _ S _ bU _ => IsEquivariantPoints p S bU → DigitProductReciprocity p l S bU → CyclotomicLayerHeckeCharacters p l S bU

theorem cyclotomicLayerHeckeCharacters_of_digits (RP : RepresentationClauseType) (h5 : DigitProductReciprocityStatement RP) (h6 : HeckeCharactersOfDigits) (hD : TwistedDigitSums.DigitSumSeparability) : CyclotomicLayerHeckeCharactersExist RP := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB hk hR
  exact h6 hD p l n hp hl hpl hn ka K hK hC S hS bU kl hB
    (h5 p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hR)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
