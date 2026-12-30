import Gln.Functoriality.SmallRank.Statements.EllipticCurves.HasseWeil
open NumberField
namespace ModularityOverCMFields
def HasseWeilCMField : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  TotallyRealModularity.HasseWeilFull W
end ModularityOverCMFields
