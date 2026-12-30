import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Assembly
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.TrivialCenter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.CharactersOnCyclicClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwinedSubgroupClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Isomorphism
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Part02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Main
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.Generation
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.Reduction

namespace PadicSections
namespace G

theorem nf0Each_of_open (hK : TypeZeroMarkedElements.InertiaDualCharacters) (hKe : AutFiltrationInduction.AuxiliaryKernelStatement) (hCm : AutFiltrationInduction.AuxiliaryClassStatement)
    (hIn : Nf0SL2.MatchesDifferByInnerAutomorphism) (hF : Nf0DenFrob) : Nf0Each :=
  nf0Each_of_leaves
    (matchExtensionOfRigidityUnit_of_steps hIn intertwined_closed_subgroup_holds compatible_iso_holds (of_tyL (typeZeroMarkedProperties_of_inertiaDualCharacters hK)) cu_holds₂)
    (AutFiltrationInduction.markedProLActionRigidity_of_open hKe hCm AutFiltrationInduction.pw) (typeZeroMarkedProperties_of_inertiaDualCharacters hK) (lastMarkedUnitValue_of_inertiaDualCharacters hK)
    (nf0DenL_of_frob hF) (nf0GenL_of_frob hF)

theorem nf0Core_of_open (hK : TypeZeroMarkedElements.InertiaDualCharacters) (hKe : AutFiltrationInduction.AuxiliaryKernelStatement) (hCm : AutFiltrationInduction.AuxiliaryClassStatement)
    (hIn : Nf0SL2.MatchesDifferByInnerAutomorphism) (hF : Nf0DenFrob) : Nf0Core :=
  nf0Core_of_each (nf0Each_of_open hK hKe hCm hIn hF) offFinitePlaces_holds

end G
end PadicSections
