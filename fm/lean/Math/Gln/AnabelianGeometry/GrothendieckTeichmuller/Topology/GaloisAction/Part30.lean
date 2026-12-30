import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part31
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part32

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory

theorem pX1 : X1 := ⟨exists_cyclotomicCharacter, fun H L _ _ _ _ _ _ _ _ _ _ φ g c m => profinitePow_properties H L φ g c m⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
