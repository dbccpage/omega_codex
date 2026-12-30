import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem normal_form_of_slice (slc_holds : ConfigurationSlice) :
    ContinuousNormalForm := by
  intro I i k h
  obtain ⟨s, hs, -⟩ := slc_holds I i k 0 1 h zero_ne_one
  exact ⟨s, hs⟩

end PadicSections.GrothendieckTeichmullerTheory.T
