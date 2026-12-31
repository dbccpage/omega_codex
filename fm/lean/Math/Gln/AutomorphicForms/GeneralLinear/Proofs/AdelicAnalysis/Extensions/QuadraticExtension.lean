import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Extensions.RelativeAverage

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticExtensionData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : St_bas → St_box → St_sa → St_psi → St_avg → St_four → St_ext → QuadraticExtensionDatumExists := by
  intro hB hBox hS hP hAv _ hE k k' _ _ _ _ _ _ _ h2
  obtain ⟨X⟩ := hE k k'
  obtain ⟨θ, c, h0, h1, hθ⟩ := quad k k' h2
  refine ⟨{ toExt := X, θ := θ, c := c, hψ := fun x => ?_ }, fun x => ?_, fun ι _ F hF hPer => ?_⟩
  · rw [psi_rel hB hS hP, h1, map_one, one_mul]
  · show psi (algebraMap k' _ c * X.ι x) = 1
    rw [psi_rel hB hS hP, h0, map_zero, zero_mul, ← map_zero (algebraMap k (Ad k))]
    exact (hP k).2.2.2.1 0
  · exact avg_rel hB hBox hS hAv X θ hθ ι F hF hPer

end GeneralLinearForms.Proofs₂.QuadraticExtensionData
