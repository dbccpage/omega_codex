import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.RightChangeOfVariables
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MixedParameterIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitOrbitStepPositive

variable {x : LocalCorrespondence.LF} {r : ℕ}

theorem map_pair_mulVec (D : LocalCorrespondence.Ms x) (a b : x.G r) :
    (muP D r).map (fun z => (a.val *ᵥ z.1, b.val *ᵥ z.2)) =
      (ENNReal.ofReal ‖a.val.det‖⁻¹ • Measure.pi fun _ : Fin r => D.dx).prod
        (ENNReal.ofReal ‖b.val.det‖⁻¹ • Measure.pi fun _ : Fin r => D.dx) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have ea : (trG a).val = a.valᵀ := rfl
  have eb : (trG b).val = b.valᵀ := rfl
  have e : (fun z : (Fin r → x.K) × (Fin r → x.K) => (a.val *ᵥ z.1, b.val *ᵥ z.2)) =
      Prod.map (fun v => v ᵥ* (trG a).val) (fun v => v ᵥ* (trG b).val) := by
    funext z
    simp only [Prod.map, ea, eb, vecMul_transpose]
  have da : ‖a.val.det‖ = ‖(trG a).val.det‖ := by rw [ea, det_transpose]
  have db : ‖b.val.det‖ = ‖(trG b).val.det‖ := by rw [eb, det_transpose]
  rw [e, da, db, ← SymplecticTransfer.vec_map_vecMul, ← SymplecticTransfer.vec_map_vecMul]
  exact (Measure.map_prod_map _ _ (SymplecticTransfer.vecMulH (trG a)).toMeasurableEquiv.measurable
    (SymplecticTransfer.vecMulH (trG b)).toMeasurableEquiv.measurable).symm

theorem meas_mulVec {α : Type} [MeasurableSpace α] (A : α → Matrix (Fin r) (Fin r) x.K)
    (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun q : α × ((Fin r → x.K) × (Fin r → x.K)) => A q.1 *ᵥ q.2.1 := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    ((hA i j).comp measurable_fst).mul ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))

theorem meas_mulVec2 {α : Type} [MeasurableSpace α] (B : Matrix (Fin r) (Fin r) x.K) :
    Measurable fun q : α × ((Fin r → x.K) × (Fin r → x.K)) => B *ᵥ q.2.2 := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))

theorem skew_int {α : Type} [MeasurableSpace α] (D : LocalCorrespondence.Ms x) (μ : Measure α) [SFinite μ]
    (A : α → x.G r) (hA : ∀ i j, Measurable fun a => (A a).val i j)
    (hAi : ∀ i j, Measurable fun a => (A a)⁻¹.val i j)
    (d : ℝ) (hd0 : 0 < d) (hd : ∀ a, ‖(A a).val.det‖ = d) (b : x.G r)
    (F : α × ((Fin r → x.K) × (Fin r → x.K)) → ℂ)
    (hF : Integrable (fun q => F (q.1, ((A q.1).val *ᵥ q.2.1, b.val *ᵥ q.2.2))) (μ.prod (muP D r))) :
    Integrable F (μ.prod (muP D r)) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let S : (α × ((Fin r → x.K) × (Fin r → x.K))) ≃ᵐ (α × ((Fin r → x.K) × (Fin r → x.K))) :=
    { toFun := fun q => (q.1, ((A q.1).val *ᵥ q.2.1, b.val *ᵥ q.2.2))
      invFun := fun q => (q.1, ((A q.1)⁻¹.val *ᵥ q.2.1, (b⁻¹).val *ᵥ q.2.2))
      left_inv := fun q => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
          simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      right_inv := fun q => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
          simp only [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
      measurable_toFun := measurable_fst.prodMk ((meas_mulVec _ hA).prodMk (meas_mulVec2 _))
      measurable_invFun := measurable_fst.prodMk ((meas_mulVec _ hAi).prodMk (meas_mulVec2 _)) }
  have hg : Measurable (Function.uncurry fun (a : α) (z : (Fin r → x.K) × (Fin r → x.K)) =>
      ((A a).val *ᵥ z.1, b.val *ᵥ z.2)) := (meas_mulVec _ hA).prodMk (meas_mulVec2 _)
  have hS : MeasurePreserving S (μ.prod (muP D r))
      (μ.prod ((ENNReal.ofReal d⁻¹ • Measure.pi fun _ : Fin r => D.dx).prod
        (ENNReal.ofReal ‖b.val.det‖⁻¹ • Measure.pi fun _ : Fin r => D.dx))) :=
    MeasurePreserving.skew_product (f := id) (MeasurePreserving.id μ) hg
      (Filter.Eventually.of_forall fun a => by rw [map_pair_mulVec D (A a) b, hd a])
  have hi : Integrable F (μ.prod ((ENNReal.ofReal d⁻¹ • Measure.pi fun _ : Fin r => D.dx).prod
        (ENNReal.ofReal ‖b.val.det‖⁻¹ • Measure.pi fun _ : Fin r => D.dx))) :=
    (hS.integrable_comp_emb S.measurableEmbedding).mp hF
  rw [Measure.prod_smul_left, Measure.prod_smul_right] at hi
  have hb : 0 < ‖b.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero b)
  have h1 := (integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 hd0)).ne' ENNReal.ofReal_ne_top).mp hi
  rw [Measure.prod_smul_right, Measure.prod_smul_right] at h1
  have h2 : Integrable F (ENNReal.ofReal ‖b.val.det‖⁻¹ • μ.prod (muP D r)) := h1
  exact (integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 hb)).ne' ENNReal.ofReal_ne_top).mp h2

end ArtinGaloisProofs.MixedParameterIntegrability
