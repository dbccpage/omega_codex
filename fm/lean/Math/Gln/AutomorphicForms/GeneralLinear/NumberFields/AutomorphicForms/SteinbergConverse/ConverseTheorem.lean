import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart03
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.LanglandsLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open Filter RamanujanSelberg

namespace GeneralLinearForms.Steinberg

theorem s_converse (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] (thick : ConverseThickness k) (limit : St_limit k) : St_converse k := by
  intro n hn
  obtain ⟨m, hm, H⟩ := thick n hn
  refine ⟨m, hm, fun D hD => ?_⟩
  obtain ⟨V, hV⟩ := H D hD
  obtain ⟨Y, hY⟩ := s_langlands k n _ (limit n _ _ V hV)
  exact (Descent.was k).ofI (Descent.fl k) Y _ hY
    (((Descent.degs k).inf.and_eventually D.S.eventually_cofinite_notMem).mono fun v h => (hV.unit.2 v h.2).2)

end GeneralLinearForms.Steinberg
