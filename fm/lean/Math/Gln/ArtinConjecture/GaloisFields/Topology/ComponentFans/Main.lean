import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.FiniteOrbits
import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.Spreading
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.OrderedFanOfComponentFan

theorem oFanEx_of_cFan (h : ArtinGalois.FineOrderedFan.CFanEx) : ArtinGalois.LoewnerFineOrderedFan.OFanEx := oFan_of_L (locallyFiniteOrderedFan_of_componentFans h)

end ArtinGaloisProofs.OrderedFanOfComponentFan

theorem ArtinGalois.FineOrderedFan.componentFan_holds : ArtinGalois.FineOrderedFan.OrderedFanOfComponentFan₂ := fun h => ArtinGaloisProofs.OrderedFanOfComponentFan.oFanEx_of_cFan h
