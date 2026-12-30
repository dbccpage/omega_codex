import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.ConstantsEmbedding
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.Existence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Uniqueness
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Products
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Equivariance
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Normal
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Levels
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Constants
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.Main

namespace PadicSections
namespace G

open HE

theorem kummerCharacterHypotheses_of_isFunField (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) : KummerCharacterHypotheses p l D where
  k0 := exists_constants_embedding p l hp hl hpl ka K hK D hR
  k2 := exists_isMultiplicativeKummerCharacter p l hp hl hpl ka K hK D hR unimodularCharacterDifference_holds
  k2u := isMultiplicativeKummerCharacter_unique p l hp hl hpl ka K hK D hR
  mul := isMultiplicativeKummerCharacter_mul p l hp hl hpl ka K hK D hR
  eqv := isMultiplicativeKummerCharacter_smul p l hp hl hpl ka K hK D hR
  nrm := conj_mem_GLa p l hp hl hpl ka K hK D hR
  lev := isMultiplicativeKummerCharacter_pow_eq_of_level p l hp hl hpl ka K hK D hR
  cst := kummerCharacter_constant_eq_div p l hp hl hpl ka K hK D hR

theorem blockK_holds : BlockK := blockK_of_kummerCharacterHypotheses kummerCharacterHypotheses_of_isFunField

end G
end PadicSections
