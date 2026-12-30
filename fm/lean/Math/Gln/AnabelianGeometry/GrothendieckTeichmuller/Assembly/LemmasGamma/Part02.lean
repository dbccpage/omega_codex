import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part04
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
theorem c5_of_pm_eh_hs_a4 (pm : AssemblyPremises) (heh : AssemblyAuxiliaryFirst) (hs : HS) (ha4 : ProfiniteLoopLemmas.A4) : C5 :=
  c5_of_c5a_c5b (c5a_of_pm_eh_hs_a4 pm heh hs ha4) (c5b_of_pm_eh_hs_a4 pm heh hs ha4)
end PadicSections.GrothendieckTeichmullerTheory.Y
end
