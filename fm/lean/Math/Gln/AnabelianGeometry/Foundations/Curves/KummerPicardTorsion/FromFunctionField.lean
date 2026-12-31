import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Decomposition

namespace PadicSections
namespace G

theorem constantsClosedAndFunctionField_of_functionField (hF : FunctionFieldOverClosureConstants) : ConstantsClosedAndFunctionField := by
  intro p hp ka K _ _ _ _ _ hK L hL hKL hT
  have hch := charP_closure_of_charP_base (K := K) p ka
  have hc := isAlgClosed_closureConstantField (K := K) hp
  exact ⟨hc, hF p hp ka K hK L hL hKL hT hc⟩

theorem kummerPicardCorrespondence_of_functionField (hF : FunctionFieldOverClosureConstants) (hC : KummerPicardMapExists) : KummerPicardCorrespondence :=
  kummerPicardCorrespondence_of_constantsClosed (constantsClosedAndFunctionField_of_functionField hF) hC

end G
end PadicSections
