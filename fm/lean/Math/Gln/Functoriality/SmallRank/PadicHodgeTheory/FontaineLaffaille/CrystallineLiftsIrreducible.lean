import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.FamilyOfLifts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices

namespace TameTaylorWilesSystems
theorem fLirr : T.FontaineLaffailleIrreducible := FontaineLaffailleLifts.fLirr_of fun p _ => fLess' p
end TameTaylorWilesSystems
