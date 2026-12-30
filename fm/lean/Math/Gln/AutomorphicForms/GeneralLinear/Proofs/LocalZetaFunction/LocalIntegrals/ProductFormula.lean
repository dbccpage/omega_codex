import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.PureTensorIntegral
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open MeasureTheory Set GeneralLinearForms GeneralLinearForms.RankinSelbergDefinitions

namespace GeneralLinearForms.Proofs₂.LocalZetaProductAtPlace
open GeneralLinearForms.LocalZetaFunction

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_mu → AdelicAnalysis.St_scal → AdelicAnalysis.St_avg → GodementJacquet.St_lcF2 → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → IntegralFactorsAtPlace := by
  intro bas mu _ _ _ _ _ lcF _ _ _ _ _ k _ _ _ v μ _ J _ θ Gf _ _ hG hI
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have := (mu k).1
  have hO : {x : J → v.adicCompletion k | ∀ j, ‖x j‖ ≤ 1} = univ.pi fun _ => Metric.closedBall 0 1 := by
    ext x; simp
  have hc : IsCompact {x : J → v.adicCompletion k | ∀ j, ‖x j‖ ≤ 1} := by
    rw [hO]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h0 : (Measure.pi fun _ : J => μ) {x | ∀ j, ‖x j‖ ≤ 1} ≠ 0 := by
    rw [hO, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => (Metric.measure_closedBall_pos μ _ one_pos).ne'
  have key := pure (Measure.pi fun _ : J => muA k) (Measure.pi fun _ : J => μ) (fun X j => pv v (X j)) (fun x j => ev v (x j))
    (measurable_pi_lambda fun j => ((bas k).cont.2.2 v).1.measurable.comp (measurable_pi_apply j))
    (measurable_pi_lambda fun j => ((bas k).cont.2.2 v).2.measurable.comp (measurable_pi_apply j))
    (fun X y => by ext j; simp [((bas k).ev v (y j)).2.1])
    Gf (fun X y => by rw [add_comm]; exact hG X y) θ {x | ∀ j, ‖x j‖ ≤ 1} hc.measurableSet hc.measure_lt_top.ne
    (fun y => by simp) hI
  have hc0 : (((Measure.pi fun _ : J => μ) {x | ∀ j, ‖x j‖ ≤ 1}).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h0, hc.measure_lt_top.ne⟩)
  have e : ∫ X, (if ∀ j, ‖pv v (X j)‖ ≤ 1 then Gf X else 0) ∂muP k J =
      ∫ X, ({x : J → v.adicCompletion k | ∀ j, ‖x j‖ ≤ 1}).indicator (fun _ => (1 : ℂ)) (fun j => pv v (X j)) * Gf X ∂muP k J := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    beta_reduce
    by_cases h : ∀ j, ‖pv v (X j)‖ ≤ 1
    · rw [if_pos h, indicator_of_mem (show (fun j => pv v (X j)) ∈ {x : J → v.adicCompletion k | ∀ j, ‖x j‖ ≤ 1} from h), one_mul]
    · rw [if_neg h, indicator_of_notMem (show (fun j => pv v (X j)) ∉ {x : J → v.adicCompletion k | ∀ j, ‖x j‖ ≤ 1} from h), zero_mul]
  change _ * _ = (∫ X, _ ∂muP k J) * _ at key
  rw [e, eq_comm, div_mul_eq_mul_div, div_eq_iff hc0, mul_comm]
  exact key.symm

end GeneralLinearForms.Proofs₂.LocalZetaProductAtPlace
