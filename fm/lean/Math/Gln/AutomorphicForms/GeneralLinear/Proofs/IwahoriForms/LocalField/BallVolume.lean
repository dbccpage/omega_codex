import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.IwahoriSubgroup.CoefficientInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.SphereVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.ZetaIntegralSphereVolume (measurableSet_norm_le₂ sph_eq vol_sph)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem ball_vol (lcF : GodementJacquet.AdicCompletionProperMeasure) {v : Pl k} (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] :
    μ {x : v.adicCompletion k | ‖x‖ ≤ 1} ≠ ⊤ ∧ μ {x : v.adicCompletion k | ‖x‖ ≤ 1} ≠ 0 := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have : {x : v.adicCompletion k | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext x; simp
  rw [this]
  exact ⟨(isCompact_closedBall _ _).measure_lt_top.ne, (Metric.measure_closedBall_pos μ 0 one_pos).ne'⟩

end GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance
