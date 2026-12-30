import Mathlib

open Filter Topology MeasureTheory

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.CuspFormComparisonBackward

variable {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
theorem small (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] {F : Q → ℂ} (hF : Continuous F) (h : ∫ y, F y ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (c : Fin r → ℂ) (x : Fin r → Q), ∑ i, c i = 1 ∧ ∀ y, ‖∑ i, c i * F (x i + y)‖ < ε := by
  let G : C(Q, C(Q, ℂ)) := ContinuousMap.curry ⟨fun p : Q × Q => F (p.1 + p.2), hF.comp continuous_add⟩
  have hi : Integrable G μ := G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : ∫ x, G x ∂μ = 0 := by
    ext y
    rw [ContinuousMap.integral_apply hi]
    exact (integral_add_right_eq_self F y).trans h
  have hm : ∫ x, G x ∂μ ∈ closure (convexHull ℝ (Set.range G)) :=
    (convex_convexHull ℝ _).closure.integral_mem isClosed_closure (.of_forall fun x => subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩)) hi
  rw [h0, Metric.mem_closure_iff] at hm
  obtain ⟨f, hf, hd⟩ := hm ε hε
  obtain ⟨ι, _, w, z, -, h1, h2, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hf
  choose x hx using h2
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, fun i => w (e i), fun i => x (e i), ?_, fun y => ?_⟩
  · rw [e.sum_comp fun i => (w i : ℂ), ← Complex.ofReal_sum, h1, Complex.ofReal_one]
  · rw [e.sum_comp fun i => (w i : ℂ) * F (x i + y)]
    rw [dist_zero_left] at hd
    refine lt_of_eq_of_lt (congrArg _ ?_) (((∑ i, w i • z i).norm_coe_le_norm y).trans_lt hd)
    rw [ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hx i]; rfl

end GeneralLinearForms.RamanujanBridge.CuspFormComparisonBackward
