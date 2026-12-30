import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugationClosed.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_conjugation : ST.componentStableResiduallyTrivialConj (p := p) := fun C w 𝒦 _ _ hE kr X ρ hX V W hW hV hc hP =>
  haveI := hE
  conjugate_point_mem_component C w 𝒦 kr X ρ hX V W hW hV hc hP

end ArtinAllFieldsProofs.CrystallinePath
