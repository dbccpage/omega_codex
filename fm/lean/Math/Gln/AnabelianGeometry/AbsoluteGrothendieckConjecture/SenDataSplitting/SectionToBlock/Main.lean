import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.EtaOfSolution

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem section_gives_block_of_solution_and_eigensection (hR : GaussFieldAbelConverse.RestrictionStatement) (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPoint p) (hX : twistedCoboundarySolutionExists₄ p)
    (hCl : eigensectionInKernelExists₂ p) : GenusZeroSectionGivesBlock p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hcoc hfac
  refine ⟨gHom_ab_comp_of_factorsThroughFiniteQuotient₂ hR X M z L x0 F hL A res cc hres hV hcoc hfac, fun hne hzero => ?_⟩
  obtain ⟨x, hx⟩ := hX X M z L x0 F hL A res cc hio hres hU hV hcoc hfac hzero
  exact ⟨x, hCl X M z L x0 F hL A res cc hio hres hU hV hcoc hfac hne hzero x hx,
    eta_of_twisted_coboundary_solution₂ hR hHy hCL1 X M z L x0 F hL A res cc hres hV hcoc hfac x hx, hx⟩

end
end AbsoluteGrothendieck.W71.Pn
