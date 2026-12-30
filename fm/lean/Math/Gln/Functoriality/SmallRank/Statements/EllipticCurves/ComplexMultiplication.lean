import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
open NumberField
noncomputable section
namespace TotallyRealModularity
def SerreCMCriterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
  IsOfCMType W → EllipticTateModule.HasComplexMultiplication₂ W
def SatoTateNonCMTotallyReal : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  ¬ EllipticTateModule.HasComplexMultiplication₂ W → SatoTate W
end TotallyRealModularity
