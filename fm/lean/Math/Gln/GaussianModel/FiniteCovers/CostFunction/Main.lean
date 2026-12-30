import Gln.GaussianModel.FiniteCovers.CostFunction.UnitStrip
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.Main
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Main

namespace FiniteCoverTheory.Cost
open GaussianFoundations

theorem legsAreBounded_of_hasRate {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} [P.HasInfinity] (χ : P.Gauss)
    (d : HasNoDiffusionPart P.energy P.ι) (r : HasRate P.D P.θ) : Isolation.LegsAreBounded P := fun G F off poly =>
  have : Fact (G.sites ⊆ P.sitesᶜ) := ⟨off.subset_compl_right⟩
  have ⟨T, _⟩ := exists_target χ d r
  T.longBoundedAssumption_of_marksFit_of_testsFit poly (T.marksFit G F.a) (T.testsFit_holds G F.a)

end FiniteCoverTheory.Cost
