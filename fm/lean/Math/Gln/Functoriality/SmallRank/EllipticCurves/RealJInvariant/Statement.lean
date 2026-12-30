import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
open NumberField
namespace TotallyRealModularity
def RealJModularityCMField : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  IsCMField.complexConj K W.j = W.j → EllipticTateModule.IsModular W ∧ HasseWeil W
def HasCMOfJZeroOr1728 : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic],
  W.j = 0 ∨ W.j = 1728 → EllipticTateModule.HasComplexMultiplication₂ W
end TotallyRealModularity
