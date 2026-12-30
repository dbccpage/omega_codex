import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.DualCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Kernel
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Commutator
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.InnerFromDensity
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.Density

namespace PadicSections
namespace G

theorem nf0Each_of_denFrob (hF : Nf0DenFrob) : Nf0Each :=
  nf0Each_of_open MarkedDualCharacters.inertiaDualCharacters_holds AutFiltrationInduction.discrepancyMemNextLevel_holds AutFiltrationInduction.commutatorClass_holds
    (Nf0SL2F.in_of_dens Nf0SL2D.fibreProductDensity_holds) hF

theorem nf0Core_of_denFrob (hF : Nf0DenFrob) : Nf0Core :=
  nf0Core_of_open MarkedDualCharacters.inertiaDualCharacters_holds AutFiltrationInduction.discrepancyMemNextLevel_holds AutFiltrationInduction.commutatorClass_holds
    (Nf0SL2F.in_of_dens Nf0SL2D.fibreProductDensity_holds) hF

end G
end PadicSections
