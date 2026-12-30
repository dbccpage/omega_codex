import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.SmoothnessStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldOfClosedField

namespace PadicSections
namespace K

universe u

theorem residueFieldIsAlgClosed_holds₂ : ResidueFieldIsAlgClosed.{u} := fun _ _ _ O => isAlgClosed_residueField_valuationSubring₇ O

end K
end PadicSections
