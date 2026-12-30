import Gln.AutomorphicForms.GeneralLinear.Assembly.Eigenforms.ConstantTermIntegral

open NumberField RamanujanSelberg MeasureTheory

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.RankinSelbergDefinitions

theorem cuspConstantTermsVanish_holds : CuspConstantTermsVanish := by
  intro _ n φ h
  refine ⟨fun γ g _ => h.inv γ g, fun i hi hin g => ?_⟩
  borelize AdeleClass
  have : CompactSpace AdeleClass := compact_cls
  let μ : Measure (Fin n → Fin n → AdeleClass) := Measure.addHaar
  have e := (integral_const_term h.cont h.bdd h.inv μ i g).symm.trans (h.cusp μ i hi hin g)
  exact (smul_eq_zero.1 e).resolve_left (measureReal_univ_ne_zero)

end GeneralLinearForms.LanglandsGroupStatements
