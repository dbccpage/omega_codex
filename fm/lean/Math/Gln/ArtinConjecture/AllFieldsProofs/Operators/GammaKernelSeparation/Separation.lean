import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.SeparationStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelSeparation.BlockForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.PoleSeparation
open ArtinAllFieldsProofs.GammaKernelAssembly

theorem nodeSep : NodeSep := by
  intro p _ 𝔈 K _ F k _ _ Q L _ _ 𝔰 a b _ _ h1 t ht
  obtain ⟨⟨x, y⟩, hxy⟩ := separating_mul_prod (blockForms_separate 𝔰 h1 a) (blockForms_separate 𝔰 h1 b) t ht
  refine ⟨fun i => (x i).1, fun i => (y i).1, fun i => (x i).2, fun i => (y i).2, ?_⟩
  rw [← norm_of_isUnit hxy]
  congr 1
  simp [Finsupp.sum]

end ArtinAllFieldsProofs.PoleSeparation
