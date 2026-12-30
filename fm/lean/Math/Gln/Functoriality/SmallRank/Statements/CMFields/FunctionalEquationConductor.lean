import Gln.Functoriality.SmallRank.Statements.EllipticCurves.HasseWeilConductorRealExponents
open NumberField
namespace ModularityOverCMFields
def FunctionalEquationConductorCMField : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  TotallyRealModularity.HasseWeilCond' W
end ModularityOverCMFields
