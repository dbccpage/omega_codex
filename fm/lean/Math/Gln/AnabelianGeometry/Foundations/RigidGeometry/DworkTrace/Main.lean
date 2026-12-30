import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.ConditionalMain
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.Residue
import Gln.AnabelianGeometry.Foundations.Algebra.DerivativeUnit.Main

namespace PadicSections
namespace G
namespace DworkTraceMain

theorem dworkTrace_main_holds : PadicSections.G.GeoOfTrT.WordBlockMatrixExpansion :=
  PadicSections.G.BlkA6.dworkTrace_main_of_teichmuller_properties PadicSections.G.TeichmullerRingResidueProof.teichmullerRingResidue_holds PadicSections.G.DerivativeUnit.derivativeUnit_holds

end DworkTraceMain
end G
end PadicSections
