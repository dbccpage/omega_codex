import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicIntegration.QuasiInvariance

open Matrix MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ReductionTheory.St_mat → AllBlockMatrixIdentities → St_lin → MatrixIwasawaMeasureFormula → ParabolicIwasawaIntegration := by
  intro _ hbl hlin hpkm K _ _ _ _ μ Kp Ts hLc i l ν hν
  have : μ.IsAddHaarMeasure := hLc.haar
  have : IsProbabilityMeasure ν := hν.prob
  have hdet := (hbl K i l).det
  have hlin2 := (hlin K μ Kp Ts hLc).2
  have hu : ∀ n, ∀ᵐ x ∂muM μ n n, IsUnit (of x) := fun n => (hlin2 n n).1
  have hl := fun n l g => (hlin2 n l).2.2.1 g
  have hr := fun n l g => (hlin2 n l).2.2.2 g
  obtain ⟨c, hc, hceq⟩ := hpkm K μ Kp Ts hLc (i + l) ν (BlockParabolicSubgroup₂ K i (i + l)) (lam μ i l) hν (lam_ne hu)
    (fun y t hy => uni_mul_dg_mem_blockParabolicSubgroup y t hy) (lam_ae hdet hu) (fun p hp => ⟨lam_left hdet hl p hp, lam_right hdet hr p hp⟩)
  refine ⟨c, hc, ?_⟩
  rw [← hceq]
  have hA : ((muM μ i i).prod ((muM μ i l).prod (muM μ l l))).withDensity
      (fun x => ENNReal.ofReal (‖(of x.2.2).det‖ ^ i)) = A' μ i l := by
    rw [A', WeightedMatrixMeasure, prod_withDensity_right ρd_cont.measurable, prod_withDensity_right (g := fun z : (Fin i → Fin l → K) × (Fin l → Fin l → K) => ρd i z.2)
      (ρd_cont.measurable.comp measurable_snd)]
    rfl
  have h2 : (lam μ i l).prod ν = ((A' μ i l).prod ν).map (Prod.map Φ id) := by
    rw [lam, ← Measure.map_prod_map _ _ Φ_cont.measurable measurable_id, Measure.map_id]
  have hv : Continuous fun g : GL (Fin (i + l)) K => (of.symm g.val : Mx (i + l) K) :=
    (Units.continuous_val (M := Matrix (Fin (i + l)) (Fin (i + l)) K) :)
  have hmul : Continuous fun q : Mx (i + l) K × Mx (i + l) K => (of.symm (of q.1 * of q.2) : Mx (i + l) K) :=
    (Continuous.matrix_mul (continuous_fst (X := Matrix (Fin (i + l)) (Fin (i + l)) K)
      (Y := Matrix (Fin (i + l)) (Fin (i + l)) K)) continuous_snd :)
  have hGm : Measurable fun x : Mx (i + l) K × GL (Fin (i + l)) K => of.symm (of x.1 * x.2.val) :=
    hmul.measurable.comp (measurable_fst.prodMk (hv.measurable.comp measurable_snd))
  rw [hA, h2, Measure.map_map hGm (Φ_cont.measurable.prodMap measurable_id)]
  rfl

end GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
