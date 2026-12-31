import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.StepMeasurability

open RamanujanSelberg MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_sa → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg → St_mat → ReductionTheoryDef3 → St_cont → ColumnStepIteratedIntegral := by
  intro _ hsa _ havg hM hom hc k _ _ _ n l ν B hl hZ
  have := hZ.sf
  have M := hM (Ad k) n
  have hB := hZ.zB
  have hL : ∀ f : G k n → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂columnStepMeasure l ν = ∫⁻ x, ∫⁻ y, f (y * col l x) ∂ν ∂muP k (Fin l) := fun f hf => lint hc f hf
  have hmB : MeasurableSet (columnStepDomain l B) := meas_B hM hsa hc hl hB hZ.mB
  have hD : MeasurableSet (Set.univ.pi fun _ : Fin l => D0 k) := MeasurableSet.univ_pi fun _ => (hsa k).2.1
  have hzs : ∀ x (y : G k n), IsUnipotentTrivialColumns₂ (l + 1) y → IsUnipotentTrivialColumns₂ l (y * col l x) := fun x y hy =>
    (M.zs l).2.1 _ _ (columnUnipotent_of_succ hy) (M.col l x 0).1
  have h7 : ∀ f : G k n → ℝ≥0∞, Measurable f → IsInvariantUnipotentTrivialColumns (l + 1) f →
      ∫⁻ y in columnStepDomain l B, f y ∂columnStepMeasure l ν = ∫⁻ x in Set.univ.pi (fun _ => D0 k), f (col l x) ∂muP k (Fin l) := by
    intro f hf hinv
    rw [← lintegral_indicator hmB, hL _ (hf.indicator hmB), ← lintegral_indicator hD]
    congr 1; funext x
    have hae : ∀ᵐ y ∂ν, (columnStepDomain l B).indicator f (y * col l x) =
        B.indicator (fun _ => (Set.univ.pi fun _ => D0 k).indicator (fun x => f (col l x)) x) y := by
      filter_upwards [hZ.ae] with y hy
      have hm : y * col l x ∈ columnStepDomain l B ↔ x ∈ Set.univ.pi (fun _ => D0 k) ∧ y ∈ B :=
        mul_col_mem_setOf_iff M hl _ B hB hy x
      by_cases h : x ∈ Set.univ.pi (fun _ => D0 k) ∧ y ∈ B
      · rw [Set.indicator_of_mem (hm.2 h), Set.indicator_of_mem h.2, Set.indicator_of_mem h.1, hinv y (col l x) hy]
      · rw [Set.indicator_of_notMem (fun h' => h (hm.1 h'))]
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB, Set.indicator_of_notMem (fun hx => h ⟨hx, hyB⟩)]
        · rw [Set.indicator_of_notMem hyB]
    rw [lintegral_congr_ae hae, lintegral_indicator_const hZ.mB, hZ.one, mul_one]
  have h4 : columnStepMeasure l ν (columnStepDomain l B) = 1 := by
    have h := h7 (fun _ => 1) measurable_const (fun _ _ _ => rfl)
    simp only [lintegral_one, Measure.restrict_apply_univ] at h
    rw [h]
    have := (havg k (Fin l)).prob
    rw [← Measure.restrict_apply_univ]
    exact measure_univ
  have h2 : ∀ᵐ y ∂columnStepMeasure l ν, IsUnipotentTrivialColumns₂ l y := by
    rw [ae_iff]
    have hS : MeasurableSet {y : G k n | ¬ IsUnipotentTrivialColumns₂ l y} := (measurableSet_columnUnipotent hc l).compl
    rw [← lintegral_indicator_one hS, hL _ (measurable_one.indicator hS)]
    have h0 : ∀ x, ∫⁻ y, {y : G k n | ¬ IsUnipotentTrivialColumns₂ l y}.indicator 1 (y * col l x) ∂ν = 0 := by
      intro x
      rw [← lintegral_zero (μ := ν)]
      apply lintegral_congr_ae
      filter_upwards [hZ.ae] with y hy
      exact Set.indicator_of_notMem (show y * col l x ∉ {y : G k n | ¬ IsUnipotentTrivialColumns₂ l y} from fun h => h (hzs x y hy)) _
    simp only [h0, lintegral_zero]
  have h5 : ∀ y ∈ columnStepDomain l B, IsUnipotentTrivialColumns₂ l y := by
    rintro _ ⟨x, _, y, hy, rfl⟩
    exact hzs x y (hB y hy)
  have h6 : ∃ C, columnStepDomain l B ⊆ BoundedEntriesSet₂ C := by
    obtain ⟨C0, hC0⟩ := hZ.om
    obtain ⟨R, hR⟩ := (hsa k).2.2.1
    refine ⟨n * C0 * max R ‖(1 : EE k)‖, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ((hom k n).mul C0 _ y (hC0 hy)).2 _ (col_mem_boundedSet M (fun a => hR (hx a (Set.mem_univ a))))
  exact ⟨hL, h2, hmB, h4, h5, h6, h7⟩

end GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage
