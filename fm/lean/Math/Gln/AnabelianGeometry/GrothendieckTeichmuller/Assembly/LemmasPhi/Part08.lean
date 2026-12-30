import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasBeta.Part08

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial Filter Topology

theorem k7_holds₂ : K7 := fun L b0 fb => Z.xiClauseFive_holds (xiClauseFour_holds L assembly_LQ) b0 fb

end PadicSections.GrothendieckTeichmullerTheory.X
