import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {P : Type} [Field P] [CharP P p] [PerfectRing P p]

def TwistedFrobeniusOperator (f m : ℕ) (b x : WittFractionField p P) : WittFractionField p P := b * (⇑(fb p))^[f] x / (p : WittFractionField p P) ^ m

end Loc
end G
end PadicSections
