import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeightedL1Norm

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  (ν : Measure H) [ν.IsMulLeftInvariant] (N : H → ℝ)

abbrev wm : Measure H := ν.withDensity fun x => ENNReal.ofReal (N x)

variable {N} (hN : Continuous N) (h0 : ∀ x, 0 ≤ N x) (hm : ∀ x y, N (x * y) ≤ N x * N y)
include hN h0 hm

theorem map_le (y : H) : (wm ν N).map (fun x => y⁻¹ * x) ≤ ENNReal.ofReal (N y) • wm ν N := by
  have hw : Measurable fun x => ENNReal.ofReal (N x) := hN.measurable.ennreal_ofReal
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply (measurable_const_mul _) hA, Measure.smul_apply, withDensity_apply _ hA,
    withDensity_apply _ (measurable_const_mul _ hA), smul_eq_mul, ← lintegral_const_mul _ hw]
  have h := (measurePreserving_mul_left ν y⁻¹).setLIntegral_comp_preimage hA
    (f := fun b => ENNReal.ofReal (N (y * b))) (hw.comp (measurable_const_mul y))
  simp only [mul_inv_cancel_left] at h
  rw [h]
  refine lintegral_mono fun b => ?_
  rw [← ENNReal.ofReal_mul (h0 y)]; exact ENNReal.ofReal_le_ofReal (hm y b)

theorem quasiMeasurePreserving_inv_mul_weighted (y : H) : Measure.QuasiMeasurePreserving (fun x => y⁻¹ * x) (wm ν N) (wm ν N) :=
  ⟨measurable_const_mul _, Measure.absolutelyContinuous_of_le_smul (map_le ν hN h0 hm y)⟩

theorem pull (y : H) {u v : H → ℂ} (h : u =ᵐ[wm ν N] v) : (fun x => u (y⁻¹ * x)) =ᵐ[wm ν N] fun x => v (y⁻¹ * x) :=
  (quasiMeasurePreserving_inv_mul_weighted ν hN h0 hm y).ae_eq h

theorem aestronglyMeasurable_comp_inv_mul_weighted (y : H) {f : H → ℂ} (hf : AEStronglyMeasurable f (wm ν N)) : AEStronglyMeasurable (fun x => f (y⁻¹ * x)) (wm ν N) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_weighted ν hN h0 hm y)

theorem nrm_le (y : H) {f : H → ℂ} (hf : AEStronglyMeasurable f (wm ν N)) :
    eLpNorm (fun x => f (y⁻¹ * x)) 1 (wm ν N) ≤ ENNReal.ofReal (N y) * eLpNorm f 1 (wm ν N) := by
  rw [eLpNorm_one_eq_lintegral_enorm (aestronglyMeasurable_comp_inv_mul_weighted ν hN h0 hm y hf), eLpNorm_one_eq_lintegral_enorm hf, ← smul_eq_mul, ← lintegral_smul_measure]
  have h1 : AEMeasurable (fun x => ‖f x‖ₑ) ((wm ν N).map fun x => y⁻¹ * x) :=
    (hf.enorm).mono_ac (quasiMeasurePreserving_inv_mul_weighted ν hN h0 hm y).2
  rw [← lintegral_map' (f := fun x => ‖f x‖ₑ) h1 (measurable_const_mul _).aemeasurable]
  exact lintegral_mono' (map_le ν hN h0 hm y) le_rfl

theorem mem (y : H) {f : H → ℂ} (hf : MemLp f 1 (wm ν N)) : MemLp (fun x => f (y⁻¹ * x)) 1 (wm ν N) :=
  (nrm_le ν hN h0 hm y hf.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

def op0 (y : H) (f : Lp ℂ 1 (wm ν N)) : Lp ℂ 1 (wm ν N) := (mem ν hN h0 hm y (Lp.memLp f)).toLp _

theorem leftTranslate_ae_eq (y : H) (f : Lp ℂ 1 (wm ν N)) : op0 ν hN h0 hm y f =ᵐ[wm ν N] fun x => f (y⁻¹ * x) := MemLp.coeFn_toLp _

theorem norm_leftTranslate_le (y : H) (f : Lp ℂ 1 (wm ν N)) : ‖op0 ν hN h0 hm y f‖ ≤ N y * ‖f‖ := by
  rw [op0, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (h0 y), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).ne) (nrm_le ν hN h0 hm y (Lp.memLp f).aestronglyMeasurable)

def op (y : H) : Lp ℂ 1 (wm ν N) →ₗ[ℂ] Lp ℂ 1 (wm ν N) where
  toFun := op0 ν hN h0 hm y
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [leftTranslate_ae_eq ν hN h0 hm y (f + g), leftTranslate_ae_eq ν hN h0 hm y f, leftTranslate_ae_eq ν hN h0 hm y g, pull ν hN h0 hm y (Lp.coeFn_add f g),
      Lp.coeFn_add (op0 ν hN h0 hm y f) (op0 ν hN h0 hm y g)] with x a b c d e
    rw [a, d, e, Pi.add_apply, Pi.add_apply, b, c]
  map_smul' t f := by
    refine Lp.ext ?_
    filter_upwards [leftTranslate_ae_eq ν hN h0 hm y (t • f), leftTranslate_ae_eq ν hN h0 hm y f, pull ν hN h0 hm y (Lp.coeFn_smul t f),
      Lp.coeFn_smul t (op0 ν hN h0 hm y f)] with x a b d e
    rw [a, d, RingHom.id_apply, e, Pi.smul_apply, Pi.smul_apply, b]

end GeneralLinearForms.Proofs₂.WeightedL1Norm
