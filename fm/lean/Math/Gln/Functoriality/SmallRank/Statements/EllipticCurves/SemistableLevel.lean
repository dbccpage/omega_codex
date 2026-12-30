import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ConductorFunctionalEquation
open NumberField IsDedekindDomain
noncomputable section
namespace TotallyRealModularity
def SemistableModularityLevel : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  (∀ v, ¬ (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F)) →
  ∃ f, IsCond W f ∧ (Function.support f).Finite ∧ FunEq W f ∧ ModularLevel W f
end TotallyRealModularity
