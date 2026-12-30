import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart01

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem divisionIsGraph_of (hy : Hy) (rk : ForgetTransportLiftCompatibility) : DivisionIsGraph := fun e K _ L x x' hL hτ hx =>
  ⟨divisionPairs_functional hy e K L x x' hL hτ hx, fst_image_divisionPairs hy e K L x x' hL hτ hx, snd_image_divisionPairs hy rk e K L x x' hL hτ hx,
    forget_image_divisionPairs hy rk e K L x x' hL hτ hx⟩

end PadicSections.GrothendieckTeichmullerTheory.R
