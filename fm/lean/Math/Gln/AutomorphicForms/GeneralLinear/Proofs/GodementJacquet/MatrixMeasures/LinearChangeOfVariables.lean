import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.PolynomialZeroSetNull
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open MeasureTheory Matrix Set
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalFieldLinearChange

theorem coe_nnreal_smul_measure_eq {α : Type} [MeasurableSpace α] (c : ℝ≥0) (ν : Measure α) : (c : ℝ≥0∞) • ν = c • ν := by
  ext s _
  simp only [Measure.smul_apply]
  rfl

theorem rows_map' {ι α : Type} [Fintype ι] [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (f : α → α)
    (hf : Measurable f) (r : ℝ) (hr : 0 ≤ r) (h : ν.map f = ENNReal.ofReal r • ν) :
    (Measure.pi fun _ : ι => ν).map (fun x i => f (x i)) = ENNReal.ofReal (r ^ Fintype.card ι) • Measure.pi fun _ : ι => ν := by
  have h' : ν.map f = r.toNNReal • ν := by rw [h, ← coe_nnreal_smul_measure_eq]; rfl
  rw [rows_map ν f hf _ h', ← coe_nnreal_smul_measure_eq, ENNReal.coe_pow, ENNReal.ofReal_pow hr]
  rfl

theorem main : GeneralLinearForms.GodementJacquet.St_lin := by
  intro K _ _ _ _ μ Kp Ts hL
  have := hL.haar
  have : NullSingletonClass μ := ⟨fun a => by
    have h := measure_preimage_add μ (-a) {0}
    have e : ((fun h => -a + h) ⁻¹' ({0} : Set K)) = {a} := by
      ext x; simp [eq_comm]
    rw [e] at h
    rw [h, hL.null]⟩
  have hvec : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : Matrix ι ι K), g.det ≠ 0 →
      (Measure.pi fun _ : ι => μ).map (g *ᵥ ·) = ENNReal.ofReal ‖g.det‖⁻¹ • Measure.pi fun _ => μ :=
    fun ι _ _ g hg => vec_map μ hL.scal g hg
  refine ⟨fun ι _ g hg => ?_, fun n l => ⟨?_, ?_, ?_, ?_⟩⟩
  · convert hvec ι g hg
  · exact sing_null μ n
  · exact tr_mp μ
  · intro g
    have hg : g.val.det ≠ 0 := g.isUnit.map Matrix.detMonoidHom |>.ne_zero
    have e : (fun x : Fin n → Fin l → K => of.symm (g.val * of x)) =
        (fun (z : Fin l → Fin n → K) a b => z b a) ∘ ((fun y b => g.val *ᵥ y b) ∘ (fun (x : Fin n → Fin l → K) b a => x a b)) := by
      funext x a b
      simp [Matrix.mul_apply, mulVec, dotProduct]
    have hR : Measurable (fun (y : Fin l → Fin n → K) b => g.val *ᵥ y b) :=
      measurable_pi_lambda fun b => (cont_mulVec _).measurable.comp (measurable_pi_apply b)
    rw [e, ← Measure.map_map (tr_mp μ).measurable (hR.comp (tr_mp μ).measurable),
      ← Measure.map_map hR (tr_mp μ).measurable]
    show Measure.map _ (Measure.map _ (Measure.map _ (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin l => μ))) = _
    rw [(tr_mp μ).map_eq, rows_map' _ _ (cont_mulVec _).measurable _ (inv_nonneg.2 (norm_nonneg _)) (hvec _ _ hg),
      Measure.map_smul _ (tr_mp μ).measurable.aemeasurable, (tr_mp μ).map_eq, Fintype.card_fin]
    rfl
  · intro g
    have hg : g.val.transpose.det ≠ 0 := by
      rw [det_transpose]; exact g.isUnit.map Matrix.detMonoidHom |>.ne_zero
    have e : (fun x : Fin n → Fin l → K => of.symm (of x * g.val)) = (fun x a => g.val.transpose *ᵥ x a) := by
      funext x a b
      simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [e]
    show Measure.map _ (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin l => μ) = _
    rw [rows_map' _ _ (cont_mulVec _).measurable _ (inv_nonneg.2 (norm_nonneg _)) (hvec _ _ hg), det_transpose,
      Fintype.card_fin]
    rfl

end GeneralLinearForms.GodementJacquet.LocalFieldLinearChange
