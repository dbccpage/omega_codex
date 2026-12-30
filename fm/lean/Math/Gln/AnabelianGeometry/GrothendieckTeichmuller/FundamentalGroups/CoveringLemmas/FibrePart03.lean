import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem fibration_moduli_of (hFibD : FibD) (slc_holds : ConfigurationSlice) :
    FibM := by
  intro I _ _ a u v
  obtain ⟨s, x, rfl, h1, h2⟩ := exists_section_puncturedLineFamily_homeomorph slc_holds I a
  exact bijOn_discretePathMap_comp_ker (PuncturedLineFamily.fib s x) (PuncturedLineFamily.up s) h1 _ _ h2 u v ((hFibD _ I s).2 x u v)

end PadicSections.GrothendieckTeichmullerTheory.T
