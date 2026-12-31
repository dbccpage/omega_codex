import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Independence
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Torsion
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Spanning
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Factorization
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.LeadingTerm
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.BracketInSpanKey

namespace PadicSections
namespace G

theorem LyndonWordBrackets.leaves : LyndonWordBrackets.Leaves :=
  ⟨LyndonWordBrackets.spanOf (LyndonWordBrackets.keyOf LyndonWordBrackets.fact), LyndonWordBrackets.indepOf (LyndonWordBrackets.leadOf LyndonWordBrackets.fact) (LyndonWordBrackets.triOf LyndonWordBrackets.fact),
    LyndonWordBrackets.tors⟩

end G
end PadicSections
