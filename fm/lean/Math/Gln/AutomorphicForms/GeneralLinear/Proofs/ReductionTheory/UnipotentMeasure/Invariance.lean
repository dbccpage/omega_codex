import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.MeasurePreservingMaps

open NumberField Filter MeasureTheory Matrix
open scoped ENNReal NNReal Topology
open RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

theorem main : GeneralLinearForms.AdelicAnalysis.AllIdeleLogNormProperties → GeneralLinearForms.AdelicAnalysis.St_avg → GeneralLinearForms.ReductionTheory.St_mat → GeneralLinearForms.ReductionTheory.ReductionTheoryDef3 → GeneralLinearForms.ReductionTheory.St_cont →
    GeneralLinearForms.ReductionTheory.ColumnStepIteratedIntegral → GeneralLinearForms.ReductionTheory.ColumnStepTranslationInvariance := by
  intro hL hA hM _ hC hZA k _ _ _ n l ν B hl hZ
  have hcol : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad k) → G k n) := (hC k n l).1
  have := (hA k (Fin l)).haar
  have hcj : ∀ a : G k n, Measurable fun y : G k n => a⁻¹ * y * a := fun a =>
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨w, z', hz', rfl⟩ := (hM (Ad k) n).zc l z hz
    constructor
    · refine key hZA hC hl hZ _ (measurable_const_mul _) (w + ·) (measurable_const_add w)
        (map_add_left_eq_self _ w) (fun _ y => z' * ((RankinSelbergDefinitions.col l (-w))⁻¹ * y * RankinSelbergDefinitions.col l (-w))) ?_ ?_ ?_
      · exact (continuous_const.mul ((continuous_const.mul continuous_snd).mul continuous_const)).measurable
      · intro x
        have e : (fun y => z' * ((RankinSelbergDefinitions.col l (-w) : G k n)⁻¹ * y * RankinSelbergDefinitions.col l (-w))) =
            (z' * ·) ∘ (fun y => (RankinSelbergDefinitions.col l (-w) : G k n)⁻¹ * y * RankinSelbergDefinitions.col l (-w)) := rfl
        rw [e, ← Measure.map_map (measurable_const_mul z') (hcj _), map_conj_col_eq_self hL hM hl hZ (-w), hZ.left z' hz']
      · intro x y
        rw [col_add hM, col_neg hM]
        group
    · refine key hZA hC hl hZ _ (measurable_mul_const _) (w + ·) (measurable_const_add w)
        (map_add_left_eq_self _ w) (fun x y => y * ((RankinSelbergDefinitions.col l x : G k n)⁻¹⁻¹ * z' * (RankinSelbergDefinitions.col l x)⁻¹)) ?_ ?_ ?_
      · exact (continuous_snd.mul (((hcol.comp continuous_fst).inv.inv.mul continuous_const).mul
          (hcol.comp continuous_fst).inv)).measurable
      · intro x
        apply hZ.right
        have hu : Uni ((RankinSelbergDefinitions.col l x : G k n)⁻¹) := by
          rw [← col_neg hM]
          exact ((hM (Ad k) n).col l (-x) (-x)).1.1
        exact ((hM (Ad k) n).nor (l + 1) (l + 1) (RankinSelbergDefinitions.col l x)⁻¹ z' le_rfl (mirabolic_of_unipotent₃ _ _ hu) hz').1
      · intro x y
        rw [add_comm w x, col_add hM]
        group
  · refine key hZA hC hl hZ _ measurable_inv Neg.neg measurable_neg (Measure.map_neg_eq_self _)
      (fun x y => (RankinSelbergDefinitions.col l x : G k n)⁻¹ * y⁻¹ * RankinSelbergDefinitions.col l x) ?_ ?_ ?_
    · exact ((((hcol.comp continuous_fst).inv.mul continuous_snd.inv).mul (hcol.comp continuous_fst))).measurable
    · intro x
      have e : (fun y => (RankinSelbergDefinitions.col l x : G k n)⁻¹ * y⁻¹ * RankinSelbergDefinitions.col l x) =
          (fun y => (RankinSelbergDefinitions.col l x : G k n)⁻¹ * y * RankinSelbergDefinitions.col l x) ∘ Inv.inv := rfl
      rw [e, ← Measure.map_map (hcj _) measurable_inv, hZ.inv, map_conj_col_eq_self hL hM hl hZ x]
    · intro x y
      rw [col_neg hM]
      group

end GeneralLinearForms.Proofs₂.UnipotentMeasureInvariance
