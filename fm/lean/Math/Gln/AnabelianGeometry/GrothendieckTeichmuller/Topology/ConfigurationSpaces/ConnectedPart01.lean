import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem connected_of (completionFactA : Cnn) :
    ConfigurationFact := by
  intro I _
  obtain ⟨h1, -, h2, -, h3⟩ := completionFactA I
  exact ⟨h1, h2, fun a => (h3 a).1⟩

end PadicSections.GrothendieckTeichmullerTheory.T
