import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Stages
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Averaging
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.ScalarExtension
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.OverClosure
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Statement

namespace PadicSections
namespace Y

theorem wildCharactersCommutantModP_holds : WildCharactersCommutantModP := by
  intro p _ g k _ ρ χ q m m0 Dt ζ P d κ w hW
  exact commutantModP_of_wildData equivariantLiftByAveraging_holds equivariantMatrixMapBaseChange_holds equivariant_matrix_map_primitive_part p g k ρ χ q m m0 Dt ζ P d κ w hW

end Y
end PadicSections
