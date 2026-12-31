import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K]

theorem continuous_bm₂ (i l : ℕ) : Continuous (fun p : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K)) =>
    (of.symm (bm p.1 p.2.1 p.2.2) : Mx (i + l) K)) := by
  unfold bm
  refine Continuous.matrix_reindex ?_ _ _
  exact Continuous.matrix_fromBlocks continuous_fst (continuous_fst.comp continuous_snd) continuous_const
    (continuous_snd.comp continuous_snd)

theorem cont_mul (n : ℕ) : Continuous (fun p : Mx n K × Mx n K => (of.symm (of p.1 * of p.2) : Mx n K)) :=
  Continuous.matrix_mul continuous_fst continuous_snd

variable [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem measurable_bm (i l : ℕ) : Measurable (fun p : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K)) =>
    (of.symm (bm p.1 p.2.1 p.2.2) : Mx (i + l) K)) := (continuous_bm₂ i l).measurable

theorem meas_phi (i l : ℕ) : Measurable (fun x : ((Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K))) ×
    GL (Fin (i + l)) K => (of.symm (bm x.1.1 x.1.2.1 x.1.2.2 * x.2.val) : Mx (i + l) K)) := by
  have hv0 : Continuous (fun g : GL (Fin (i + l)) K => g.val) := Units.continuous_val
  have hv : Continuous (fun g : GL (Fin (i + l)) K => (of.symm g.val : Mx (i + l) K)) := hv0
  have h1 : Measurable (fun x : ((Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K))) ×
      GL (Fin (i + l)) K => ((of.symm (bm x.1.1 x.1.2.1 x.1.2.2) : Mx (i + l) K), (of.symm x.2.val : Mx (i + l) K))) :=
    Measurable.prodMk ((measurable_bm i l).comp measurable_fst) (hv.measurable.comp measurable_snd)
  have h2 := (cont_mul (i + l) (K := K)).measurable.comp h1
  simp only [Function.comp_def, Equiv.apply_symm_apply] at h2
  exact h2

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
