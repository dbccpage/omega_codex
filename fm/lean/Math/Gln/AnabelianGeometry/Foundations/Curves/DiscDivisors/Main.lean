import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.OrdersOffDiscs
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.OrdersOnDiscs
noncomputable section
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.G.LocalCurveModels
theorem DeX_holds (hPA : ModelPatchingStatement) (hW : W1) : DeX := DeX_of (offDiscDivisorExists_isAwayFromConstantTerms hPA) (onDiscDivisorExists_isAwayFromConstantTerms hW)
theorem de_of_pa_of_w1 (hPA : ModelPatchingStatement) (hW : W1) : TwoVariableSeriesStatementOne := de_of_deX (DeX_holds hPA hW)
end PadicSections.G.LocalCurveModels.Q
