import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Scaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalMeasureScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → LocalSphericalIntegrals.LocalHaarMeasureProperties := by
  intro hQ hBs k _ _ v
  have hB := hBs k
  have hq : 1 < q v := by have := (hQ k).1 v; linarith
  have := lc hB v
  have := GeneralLinearForms.Proofs₂.AdeleRingTopology.secondCountable_adicCompletion v
  have := (mu_spec hB v).1
  refine ⟨proper hB v hq, (mu_spec hB v).1, (mu_spec hB v).2, fun c => ⟨scal hB v hq _ c, norm_eq_zpow_neg_order₃ hB v c, valuation_units_eq_exp_neg_order hB v c,
    order_uniformiser₂ hB v c, order_mul_units hB v c⟩, fun ι _ L h1 h2 h => pres hB v hq ι L h1 h2 h⟩

end GeneralLinearForms.Proofs₂.SphericalMeasureScaling
