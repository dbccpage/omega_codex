import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers

open RamanujanSelberg
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.Main.Top

class RamH : Prop where
  out : ∀ n, RamanujanBound.Statement.Ramanujan n

theorem unr [h : RamH] (k : Type) [Field k] [NumberField k] : Main.Unramified k :=
  Main.SatakeParameterComparison.unramified s_Ra_adelesLocallyCompact adelic_analysis_box_statement adelic_analysis_strong_approximation adelicAnalysis_average_holds adelicAnalysis_cusp_holds h.out

theorem fl [RamH] (k : Type) [Field k] [NumberField k] : LanglandsGroupStatements.AllRanksTemperedAE k := fun _ f _ h => h.mono fun v ⟨a, ha⟩ => ⟨a, ha, unr k f v a ha⟩

end GeneralLinearForms.UnderRamanujan
