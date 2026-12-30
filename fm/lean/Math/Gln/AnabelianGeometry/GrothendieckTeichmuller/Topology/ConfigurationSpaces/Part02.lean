import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem fibration_exact_of (hFib : Fib) (slc_holds : ConfigurationSlice) (coveringThirdLemma : TcH) (hFibM : FibM) :
    FibreSequence := by
  intro I _ _ a u v
  obtain ⟨s, x, rfl, h1, h2⟩ := exists_section_puncturedLineFamily_homeomorph slc_holds I a
  exact bijOn_profinitePathMap_comp_ker (PuncturedLineFamily.fib s x) (PuncturedLineFamily.up s) h1 _ _ h2 u v ((hFib _ I s).2 x u v)

end PadicSections.GrothendieckTeichmullerTheory.T
