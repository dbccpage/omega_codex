import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriSatakeFifth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_q1 → WhittakerRays.St_o0 → WhittakerRays.St_o3 → St_fix → ExponentMultisetUnique := by
  intro hadl hq h0 h3 hfix k _ _ _ v f α β hα hβ
  haveI := hadl k
  have hEig : Eigen f := by
    obtain ⟨g, hg, -⟩ := hα.2.2
    exact hg.mono fun w ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨o, ho⟩ := h0 k v f hEig
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  refine hfix (q v) α β hq1 (by simpa using hα.2.1) (by simpa using hβ.2.1) fun z hz => ?_
  rw [Multiset.coe_count, Multiset.coe_count, Multiset.coe_count, Multiset.coe_count, ← h3 k v f o α ho hα z hz, ← h3 k v f o β ho hβ z hz]

end GeneralLinearForms.Proofs₂.IwahoriSatakeFifth
