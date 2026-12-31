import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.RetractionStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.WittValuedStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.PassageStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.WittValuedRetraction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelPassage.Passage
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.WittBasisExpansion

theorem nodeRetract_of (hW : NodeRetractW) (hP : NullVectorPassageStatement) : ArtinAllFieldsProofs.GammaKernelAssembly.NodeRetract := by
  intro p _ Λ A B D D' h
  obtain ⟨γ, hγ, e⟩ := hW D D' h
  exact ⟨γ, hγ, hP D D' γ hγ e⟩

theorem nodeRetract : ArtinAllFieldsProofs.GammaKernelAssembly.NodeRetract := nodeRetract_of nodeRetractW ArtinAllFieldsProofs.NullVectorPassage.nodePassage

end ArtinAllFieldsProofs.WittBasisExpansion
