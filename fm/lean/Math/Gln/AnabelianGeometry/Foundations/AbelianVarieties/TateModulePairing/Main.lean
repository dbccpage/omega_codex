import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.KernelAndRange
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Products

namespace PadicSections
namespace G
namespace ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

theorem existsTorsionBasisWithWeilPairing_of (hDv : Dv) (hCn : ThetaFunctionFifthStatement) (hS2 : S2) : ExistsTorsionBasisWithWeilPairing :=
  PadicSections.G.TateModuleExistenceStatement.existsTorsionBasisWithWeilPairing_of_parts PadicSections.G.TateParametrizationKerRange.pa PadicSections.G.TateModulePairingPart01.pj PadicSections.G.TateModulePairingPart03.pb PadicSections.G.RootOfUnityAdditivity.pc
    hDv hCn hS2

end ZarhinThetaJacobians
end G
end PadicSections
