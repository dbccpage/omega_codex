import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.RationalLattice
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Barycentres
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.AtPrimes
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.OverFieldAndPlaces

namespace HeightLimitLattices
open Gr

theorem groundStatement_holds (h : Head) : GroundStatement := fun _ dg R => by
  obtain ⟨Z⟩ := exists_lat0 h dg R
  obtain ⟨B⟩ := barGoal h families_along_all_choices rational_lattice_laws Z
  obtain ⟨W, io, k⟩ := lookGoal h families_along_all_choices rational_lattice_laws spanGoal Z
  exact ⟨Z.zero, B, W, io, k⟩

end HeightLimitLattices
