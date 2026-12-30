import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowBlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowBallMeasure
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem main : GodementJacquet.AdicCompletionProperMeasure → MeasureBetweenBallsPosFinite := by
  intro hlc k _ _ v μ _ m S a b ha h1 h2
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI s1 : SigmaFinite μ := inferInstance
  haveI s2 : (Measure.pi fun _ : Fin m => μ).IsOpenPosMeasure := inferInstance
  haveI s3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin m => μ) := inferInstance
  have hpos : 0 < (Measure.pi fun _ : Fin m => μ) S := by
    refine lt_of_lt_of_le (Metric.measure_ball_pos _ (0 : Fin m → v.adicCompletion k) ha) (measure_mono fun r hr => h1 ?_)
    have := Metric.mem_ball.1 hr
    rw [dist_zero_right] at this
    exact this.le
  have hfin : (Measure.pi fun _ : Fin m => μ) S < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Fin m → v.adicCompletion k) b) fun r hr => ?_) (isCompact_closedBall _ _).measure_lt_top
    rw [mem_closedBall_zero_iff]; exact h2 hr
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

end GeneralLinearForms.Proofs₂.FirstRowBallMeasure
