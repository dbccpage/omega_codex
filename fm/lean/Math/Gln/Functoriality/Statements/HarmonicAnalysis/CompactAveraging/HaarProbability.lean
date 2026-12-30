import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
open MeasureTheory MeasureTheory.Measure
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
scoped instance (priority := high) mS (C : Subgroup H) : MeasurableSpace C := borel C
scoped instance bS (C : Subgroup H) : BorelSpace C := ⟨rfl⟩
open Classical in
def hC (C : Subgroup H) : Measure C := if _h : CompactSpace C then haarMeasure ⊤ else 0
section
variable (C : Subgroup H) [hc : CompactSpace C]
theorem hC_haar : (hC C).IsHaarMeasure := by rw [hC, dif_pos hc]; infer_instance
theorem hC_prob : IsProbabilityMeasure (hC C) := by rw [hC, dif_pos hc]; exact ⟨haarMeasure_self⟩
theorem hC_int {F : C → ℂ} (h : Continuous F) : Integrable F (hC C) := by
  have := hC_prob C
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem hC_left (F : C → ℂ) (c : C) : ∫ κ, F (c * κ) ∂hC C = ∫ κ, F κ ∂hC C := by
  have := hC_haar C
  exact integral_mul_left_eq_self F c
theorem hC_right [T2Space H] (F : C → ℂ) (c : C) : ∫ κ, F (κ * c) ∂hC C = ∫ κ, F κ ∂hC C := by
  have := hC_haar C
  have := hC_prob C
  have hm : Measurable (· * c : C → C) := measurable_mul_const c
  have : IsProbabilityMeasure ((hC C).map (· * c)) := isProbabilityMeasure_map hm.aemeasurable
  have : IsFiniteMeasureOnCompacts ((hC C).map (· * c)) := inferInstance
  have A s : (hC C).map (· * c) s = haarScalarFactor ((hC C).map (· * c)) (hC C) • hC C s :=
    measure_isMulInvariant_eq_smul_of_isCompact_closure _ _ isClosed_closure.isCompact
  have Z := A Set.univ
  simp only [measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.one_eq_coe] at Z
  have e : (hC C).map (· * c) = hC C := by
    ext s _hs
    simp [A s, ← Z]
  have := integral_map_equiv (μ := hC C) (MeasurableEquiv.mulRight c) F
  rw [MeasurableEquiv.coe_mulRight, e] at this
  exact this.symm
theorem hC_pos [T2Space H] {F : C → ℝ} (h : Continuous F) (h0 : ∀ κ, 0 ≤ F κ) (h1 : ∫ κ, F κ ∂hC C = 0) (κ : C) :
    F κ = 0 := by
  have := hC_haar C
  have := hC_prob C
  have hi : Integrable F (hC C) := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := (integral_eq_zero_iff_of_nonneg h0 hi).1 h1
  exact congrFun ((h.ae_eq_iff_eq (hC C) continuous_const).1 this) κ
end
end InducedModule.AveragingAwayFromPlace
