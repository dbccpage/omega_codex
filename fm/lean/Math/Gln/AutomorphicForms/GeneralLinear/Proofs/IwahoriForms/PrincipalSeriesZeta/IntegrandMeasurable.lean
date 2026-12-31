import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.IntegrandFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section gen
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem meas_map : Measurable (fun x : (Tri n → K) × GL (Fin n) K => (of.symm (tri x.1 * x.2.val) : Mx n K)) := by
  refine measurable_pi_lambda fun a => measurable_pi_lambda fun c => ?_
  show Measurable fun x : (Tri n → K) × GL (Fin n) K => ∑ d, tri x.1 a d * x.2.val d c
  refine Finset.measurable_sum _ fun d _ => Measurable.mul ?_ ?_
  · have h1 : Measurable fun m : Tri n → K => tri m a d := by
      simp only [tri, of_apply]
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
    exact h1.comp measurable_fst
  · have : Continuous fun g : GL (Fin n) K => g.val d c := by
      have h0 : Continuous fun g : GL (Fin n) K => (g.val : Matrix (Fin n) (Fin n) K) := Units.continuous_val
      exact (continuous_apply c).comp ((continuous_apply d).comp h0)
    exact this.measurable.comp measurable_snd

theorem meas_tr : Measurable fun x : Mx n K => (of x).trace := by
  have : Continuous fun x : Mx n K => ∑ i, x i i := by fun_prop
  exact this.measurable

theorem meas_det : Measurable fun x : Mx n K => (of x).det := by
  have : Continuous fun x : Mx n K => (of x).det := Continuous.matrix_det continuous_id
  exact this.measurable

end gen

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem meas_Hs [ProperSpace (v.adicCompletion k)] {χ : v.adicCompletion k → ℂ} (hχ : Measurable χ) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : Measurable (ex0 f)) (R : ℝ) (s : ℂ) :
    Measurable (PrincipalSeriesZetaIntegrand χ f R s) := by
  unfold PrincipalSeriesZetaIntegrand
  refine (hf.mul (Measurable.ite (measurableSet_le measurable_norm measurable_const) (hχ.comp meas_tr) measurable_const)).mul ?_
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_log.comp meas_det.norm)))

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
