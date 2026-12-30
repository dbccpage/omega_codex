import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm

namespace ArtinSoluble.C.Zeta
variable (F : IntermediateField ℚ Qb) [NumberField F]

theorem isArt : IsArt F (art F) := ArtinReciprocity.isArt F

end ArtinSoluble.C.Zeta
