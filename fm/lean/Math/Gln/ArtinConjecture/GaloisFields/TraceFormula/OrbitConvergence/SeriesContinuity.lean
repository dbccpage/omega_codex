import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.Normed.Group.FunctionSeries
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalConvergence

theorem lint_le_of_cover {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [Countable G]
    [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ] {s : Set α}
    (hs : IsFundamentalDomain G s μ) (K : Set α) (hK : ∀ x, ∃ g : G, g • x ∈ K)
    (f : α → ℝ≥0∞) (hf : ∀ (g : G) x, f (g • x) = f x) :
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in K, f x ∂μ := by
  rw [hs.setLIntegral_eq_tsum' f K]
  have hcov : s ⊆ ⋃ g : G, g • K ∩ s := by
    intro x hx
    obtain ⟨g, hg⟩ := hK x
    exact mem_iUnion.2 ⟨g⁻¹, ⟨mem_smul_set.2 ⟨g • x, hg, by simp⟩, hx⟩⟩
  calc ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in ⋃ g : G, g • K ∩ s, f x ∂μ := lintegral_mono_set hcov
    _ ≤ ∑' g : G, ∫⁻ x in g • K ∩ s, f x ∂μ := lintegral_iUnion_le _ _
    _ = ∑' g : G, ∫⁻ x in g • K ∩ s, f (g⁻¹ • x) ∂μ := by simp only [hf]

theorem lint_lt_top_of_cover {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [Countable G]
    [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ] {s : Set α}
    (hs : IsFundamentalDomain G s μ) (K : Set α) (hKm : MeasurableSet K) (hKμ : μ K < ⊤)
    (hK : ∀ x, ∃ g : G, g • x ∈ K)
    (f : α → ℝ≥0∞) (hf : ∀ (g : G) x, f (g • x) = f x) (B : ℝ≥0∞) (hB : B < ⊤) (hfB : ∀ x ∈ K, f x ≤ B) :
    ∫⁻ x in s, f x ∂μ < ⊤ := by
  refine (lint_le_of_cover hs K hK f hf).trans_lt ?_
  calc ∫⁻ x in K, f x ∂μ ≤ ∫⁻ _ in K, B ∂μ := setLIntegral_mono' hKm hfB
    _ = B * μ K := setLIntegral_const K B
    _ < ⊤ := ENNReal.mul_lt_top hB hKμ

theorem cont_tsum {X ι E : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [NormedAddCommGroup E]
    [CompleteSpace E] (f : ι → X → E) (hf : ∀ i, Continuous (f i))
    (hM : ∀ C : Set X, IsCompact C → ∃ u : ι → ℝ, Summable u ∧ ∀ i x, x ∈ C → ‖f i x‖ ≤ u i) :
    Continuous fun x => ∑' i, f i x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds x
  obtain ⟨u, hu, hfu⟩ := hM C hC
  exact (continuousOn_tsum (fun i => (hf i).continuousOn) hu (fun i y hy => hfu i y hy)).continuousAt hxC

end ArtinGaloisProofs.OrbitalConvergence
