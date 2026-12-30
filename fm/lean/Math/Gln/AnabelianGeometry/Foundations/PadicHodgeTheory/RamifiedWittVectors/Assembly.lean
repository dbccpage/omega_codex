import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Statements
namespace PadicSections.G.RamifiedWittAssembly
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions
theorem glue (hL : Loc) (hI : PadicSections.G.LocalFieldIntegersDefinitions.Int) : M1 := by
  intro l _ B _ _ O sh θ₀ k ϖ q hT hU
  obtain ⟨A, iA, a0, pr, te, θ, w, hw, hS⟩ := hI l B O sh θ₀ k ϖ q hT hU
  exact hL l B O sh k ϖ q hU A a0 pr te θ w hw hS
end PadicSections.G.RamifiedWittAssembly
