import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.GeometricSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.LevelSet

open Matrix MeasureTheory Complex
open scoped Classical Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
open GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] [IsUltrametricDist K] {m : ℕ}

def AA (c : ℝ) (x₀ : GL (Fin (m + 1)) K) : Set (Mx (m + 1) K) := (fun x => of.symm (x₀⁻¹.val * of x)) ⁻¹' LastRowLevelSet c

theorem cont_L (g : GL (Fin (m + 1)) K) : Continuous fun x : Mx (m + 1) K => of.symm (g.val * of x) :=
  Continuous.matrix_mul continuous_const continuous_id

theorem measurableSet_AA {c : ℝ} (hc : c ≠ 0) (x₀ : GL (Fin (m + 1)) K) : MeasurableSet (AA c x₀) :=
  (isOpen_lastRowLevelSet hc).measurableSet.preimage (cont_L _).measurable

theorem norm_det_inv (g : GL (Fin (m + 1)) K) : ‖g⁻¹.val.det‖⁻¹ = ‖g.val.det‖ := by
  have h : g⁻¹.val.det * g.val.det = 1 := by rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  have h2 : ‖g⁻¹.val.det‖ * ‖g.val.det‖ = 1 := by rw [← norm_mul, h, norm_one]
  exact inv_eq_of_mul_eq_one_right h2

theorem measureReal_AA_eq_norm_det_pow_mul (μ : Measure K) {c : ℝ} (hc : c ≠ 0) (x₀ : GL (Fin (m + 1)) K)
    (hlin : (muM μ (m + 1) (m + 1)).map (fun x => of.symm (x₀⁻¹.val * of x)) = ENNReal.ofReal (‖x₀⁻¹.val.det‖⁻¹ ^ (m + 1)) • muM μ (m + 1) (m + 1)) :
    (muM μ (m + 1) (m + 1)).real (AA c x₀) = ‖x₀.val.det‖ ^ (m + 1) * (muM μ (m + 1) (m + 1)).real (LastRowLevelSet c) := by
  have h := congrArg (fun ν => ν (LastRowLevelSet c)) hlin
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply (cont_L _).measurable (isOpen_lastRowLevelSet hc).measurableSet, norm_det_inv] at h
  rw [measureReal_def, measureReal_def, AA, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem vol_pos (μ : Measure K) [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) : 0 < (muM μ (m + 1) (m + 1)).real (LastRowLevelSet c) := by
  unfold muM
  haveI : SigmaFinite μ := inferInstance
  haveI : (Measure.pi fun _ : Fin (m + 1) => μ).IsOpenPosMeasure := inferInstance
  haveI : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
  haveI : (Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : Fin (m + 1) => μ).IsOpenPosMeasure := inferInstance
  rw [measureReal_def]
  refine ENNReal.toReal_pos ((isOpen_lastRowLevelSet hc.ne').measure_pos _ ⟨_, one_mem_lastRowLevelSet hc.le⟩).ne' ?_
  exact ((measure_mono KS_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

theorem exists_lastRowLevelSet_factor_of_mem_coset {c : ℝ} {x₀ : GL (Fin (m + 1)) K} {x : Mx (m + 1) K} (h : x ∈ AA c x₀) :
    ∃ κ : GL (Fin (m + 1)) K, of.symm κ.val ∈ (LastRowLevelSet c : Set (Mx (m + 1) K)) ∧ of x = (x₀ * κ).val := by
  have hd : (x₀⁻¹.val * of x).det ≠ 0 := by
    intro h0
    have := h.2
    change ‖(x₀⁻¹.val * of x).det‖ = 1 at this
    rw [h0] at this; simp at this
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, h, ?_⟩
  change of x = x₀.val * (x₀⁻¹.val * of x)
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem extendByZero_apply_val (f : GL (Fin (m + 1)) K → ℂ) {x : Mx (m + 1) K} {y : GL (Fin (m + 1)) K} (h : of x = y.val) : ex0 f x = f y := by
  unfold ex0
  have hu : IsUnit (of x) := h ▸ y.isUnit
  rw [dif_pos hu]; congr 1; exact Units.ext (by rw [IsUnit.unit_spec]; exact h)

theorem norm_det_mul_of_mem_lastRowLevelSet {c : ℝ} {x₀ κ : GL (Fin (m + 1)) K} (h : of.symm κ.val ∈ (LastRowLevelSet c : Set (Mx (m + 1) K))) : ‖(x₀ * κ).val.det‖ = ‖x₀.val.det‖ := by
  have := h.2
  change ‖κ.val.det‖ = 1 at this
  rw [Units.val_mul, det_mul, norm_mul, this, mul_one]

end GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
