import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteTranslateGauge

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGaugeMain
open GeneralLinearForms.ArchimedeanConverse

theorem main : FiniteAdelicTranslateGauge → WhittakerProductGauge := by
  intro h k _ _ _ n S a sh w hU hsh hw
  have := h k n S a sh w 1 hU hsh hw (map_one _)
  simpa only [mul_one] using this

end GeneralLinearForms.Proofs₂.WhittakerGaugeMain
