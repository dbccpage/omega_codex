import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeFiltration.BoundedShift

namespace PadicSections
namespace G
namespace FiltrationMulShift

theorem filtration_mul_shift_holds : PadicSections.G.GeoOfAxPl.MulShiftsFiltration := by
  intro p _ k _ _ _ om q _ Fs Fb hF κ x
  exact PadicSections.G.FiltrationMulBound.exists_mul_mem_filtration_add om q κ Fs Fb hF x

end FiltrationMulShift
end G
end PadicSections
