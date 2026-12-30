import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.FirstPushforward
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section MP
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

theorem map_blockSectionChange (g₂ : Q.x.G r) (e : RowVectorPair Q n r j) :
    (muCore Q n r j Q.D.dx).map (core1 Q H g₂ e) = ENNReal.ofReal ‖(-g₂).val.det‖⁻¹ • muCore Q n r j Q.D.dx := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have m2 : Measurable (fun p : UpperBlockParams Q n r j × FixedSectionParams Q n r j => (f2 Q H e p.2 p.1, p.2)) :=
    ((by unfold f2; fun_prop : Continuous (fun p : FixedSectionParams Q n r j × UpperBlockParams Q n r j => f2 Q H e p.1 p.2)).measurable.comp
      measurable_swap).prodMk measurable_snd
  have m1 : Measurable (fun c : BlockSectionParams Q n r j => (f1 Q H g₂ e c.2 c.1, c.2)) :=
    (((cont_f1 H g₂).measurable.comp (measurable_const.prodMk measurable_id)).comp measurable_swap).prodMk
      measurable_snd
  have e1 : core1 Q H g₂ e = (fun c : BlockSectionParams Q n r j => (f1 Q H g₂ e c.2 c.1, c.2)) ∘
      Prod.map id (fun p : UpperBlockParams Q n r j × FixedSectionParams Q n r j => (f2 Q H e p.2 p.1, p.2)) := rfl
  rw [e1, ← Measure.map_map m1 (measurable_id.prodMap m2)]
  have e2 : (muCore Q n r j Q.D.dx).map (Prod.map id (fun p : UpperBlockParams Q n r j × FixedSectionParams Q n r j => (f2 Q H e p.2 p.1, p.2))) =
      muCore Q n r j Q.D.dx := by
    rw [← Measure.map_prod_map _ _ measurable_id m2, Measure.map_id, map_f2]
  rw [e2, map_f1]

theorem map_prod_blockSectionChange (g₂ : Q.x.G r) :
    ((muCore Q n r j Q.D.dx).prod (muExt Q n r j)).map (fun w => (core1 Q H g₂ w.2 w.1, w.2)) =
      ENNReal.ofReal ‖(-g₂).val.det‖⁻¹ • (muCore Q n r j Q.D.dx).prod (muExt Q n r j) := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  exact map_prod_skew_left_eq_smul _ _ (fun e c => core1 Q H g₂ e c) (continuous_blockSectionChange H g₂).measurable _ (map_blockSectionChange Q H g₂)

theorem map_prod_rowVectorPair_change (a₁ g₂ : Q.x.G r) :
    ((muCore Q n r j Q.D.dx).prod (muExt Q n r j)).map (fun w => (w.1, f3 Q H a₁ g₂ w.1 w.2)) =
      ENNReal.ofReal ‖a₁.val.det‖⁻¹ • (muCore Q n r j Q.D.dx).prod (muExt Q n r j) := by
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  refine map_prod_skew_right_eq_smul _ _ (fun c e => f3 Q H a₁ g₂ c e) (cont_f3 H a₁ g₂).measurable _ (fun c => ?_)
  have e1 : f3 Q H a₁ g₂ c = Prod.map (fun y => y ᵥ* a₁.val)
      (fun t => t ᵥ* (uniM H c.2.2.2.1).val + sV H (c.1.2 ᵥ* (g₂⁻¹).val) c.2.2.2.2) := rfl
  rw [e1, ← mul_one (ENNReal.ofReal ‖a₁.val.det‖⁻¹)]
  refine prodMap_smul _ _ (fun y => y ᵥ* a₁.val)
    (fun t => t ᵥ* (uniM H c.2.2.2.1).val + sV H (c.1.2 ᵥ* (g₂⁻¹).val) c.2.2.2.2)
    (Continuous.matrix_vecMul continuous_id continuous_const).measurable
    ((Continuous.matrix_vecMul continuous_id continuous_const).add continuous_const).measurable _ _
    (SymplecticTransfer.vec_map_vecMul _ a₁) ?_
  rw [affine_map, oneAddBaseCoordUnit_val, det_one_add_baseCoordMatrix, norm_one, inv_one, ENNReal.ofReal_one]

theorem map_Sig (a₁ g₂ : Q.x.G r) :
    ((muCore Q n r j Q.D.dx).prod (muExt Q n r j)).map (Sig Q H a₁ g₂) =
      (ENNReal.ofReal ‖a₁.val.det‖⁻¹ * ENNReal.ofReal ‖(-g₂).val.det‖⁻¹) •
        (muCore Q n r j Q.D.dx).prod (muExt Q n r j) := by
  have m1 : Measurable (fun w : BlockSectionParams Q n r j × RowVectorPair Q n r j => (core1 Q H g₂ w.2 w.1, w.2)) :=
    ((continuous_blockSectionChange H g₂).measurable.comp measurable_swap).prodMk measurable_snd
  have m2 : Measurable (fun w : BlockSectionParams Q n r j × RowVectorPair Q n r j => (w.1, f3 Q H a₁ g₂ w.1 w.2)) :=
    measurable_fst.prodMk (cont_f3 H a₁ g₂).measurable
  have e1 : Sig Q H a₁ g₂ = (fun w : BlockSectionParams Q n r j × RowVectorPair Q n r j => (w.1, f3 Q H a₁ g₂ w.1 w.2)) ∘
      (fun w : BlockSectionParams Q n r j × RowVectorPair Q n r j => (core1 Q H g₂ w.2 w.1, w.2)) := rfl
  rw [e1, ← Measure.map_map m2 m1, map_prod_blockSectionChange, Measure.map_smul, map_prod_rowVectorPair_change, smul_smul, mul_comm]
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)

theorem meas_Sig (a₁ g₂ : Q.x.G r) : Measurable (Sig Q H a₁ g₂) :=
  (measurable_fst.prodMk (cont_f3 H a₁ g₂).measurable).comp
    (((continuous_blockSectionChange H g₂).measurable.comp measurable_swap).prodMk measurable_snd)

end MP
end ArtinGaloisProofs.StepLeftSideReduction
