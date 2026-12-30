import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.BaseCase
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.AllLevels
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Part01

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

theorem markedProLActionRigidity_of_open (_hKe : AuxiliaryKernelStatement) (hCm : AuxiliaryClassStatement) (hPw : TowerAuxiliaryStatement₂) : MarkedProLActionRigidity :=
  markedProLActionRigidity_of_steps AutFiltrationLevelOne.autFiltrationBaseCase_holds hCm (automorphismFiltration_lemma1 hPw) autFiltrationLimit_holds

end AutFiltrationInduction
end G
end PadicSections
