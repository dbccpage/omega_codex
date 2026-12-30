import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.ConeAtPlaces
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.CrossedProduct
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.LimitLatticeOverField
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.LatticeAtPlaces
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.FamiliesAtPlaces

namespace HeightLimitLattices

theorem limitConeSystem_exists (h : Head) : LimitConeSystemStatement := fun _ dg T => by
  obtain ⟨W⟩ := nonempty_limitLatticeOverField h (limitLatticeCrossStatement_holds h) dg T
  refine ⟨WF.world W, fun S => ?_⟩
  obtain ⟨V⟩ := nonempty_limitLatticeAtPlaces h (limitLatticeCrossStatement_holds h) W S
  obtain ⟨F⟩ := nonempty_familyLattice h (limitLatticeCrossStatement_holds h) V
  exact ⟨WF.view F⟩

end HeightLimitLattices
