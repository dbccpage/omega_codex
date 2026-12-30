import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.AnabelianGeometry.RiemannExistence.Analysis.CutoffLemmas

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem cutoff {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (Z : Set ℂ) (hZ : Z.Finite) (hZS : Disjoint Z S) (c : Y → ℂ) :
    ∃ χ : Y → ℂ, SmoothY p χ ∧ HasCompactSupport χ ∧
      ∀ y : Y, ((p y : Base S) : ℂ) ∈ Z → ∀ᶠ y' in nhds y, χ y' = c y := by
  have := cov_t2 hc
  have key : ∀ z : ℂ, ∃ T : Y → ℂ, z ∈ Z → (SmoothY p T ∧ HasCompactSupport T ∧
      (∀ y : Y, ((p y : Base S) : ℂ) = z → ∀ᶠ y' in nhds y, T y' = c y) ∧
      (∀ y : Y, ((p y : Base S) : ℂ) ∈ Z \ {z} → ∀ᶠ y' in nhds y, T y' = 0)) := by
    intro z
    by_cases hz : z ∈ Z
    · have hzS : z ∉ S := fun h => Set.disjoint_left.mp hZS hz h
      obtain ⟨T, h1, ⟨K, hK, hKs⟩, h3, h4⟩ :=
        cutoff_one hc ⟨z, hzS⟩ (Z \ {z}) (hZ.subset Set.sdiff_subset) (by simp) c
      exact ⟨T, fun _ => ⟨h1, HasCompactSupport.of_support_subset_isCompact hK hKs,
        fun y hy => h3 y (Subtype.ext hy), h4⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose T hT using key
  refine ⟨fun y => ∑ z ∈ hZ.toFinset, T z y, ?_, ?_, ?_⟩
  · intro V s hs
    have h := ContDiffOn.sum (𝕜 := ℝ) (s := hZ.toFinset) (t := V) (f := fun z x => T z (s x))
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (fun z hz => (hT z (hZ.mem_toFinset.mp hz)).1 V s hs)
    exact h
  · refine HasCompactSupport.of_support_subset_isCompact
      (hZ.toFinset.isCompact_biUnion fun z hz => (hT z (hZ.mem_toFinset.mp hz)).2.1) ?_
    intro y hy
    by_contra hne
    apply hy
    refine Finset.sum_eq_zero fun z hz => ?_
    by_contra h
    exact hne (Set.mem_iUnion₂.mpr ⟨z, hz, subset_tsupport _ h⟩)
  · intro y hy
    have hev : ∀ z ∈ hZ.toFinset, ∀ᶠ y' in nhds y,
        T z y' = if z = ((p y : Base S) : ℂ) then c y else 0 := by
      intro z hz
      split_ifs with h
      · exact (hT z (hZ.mem_toFinset.mp hz)).2.2.1 y h.symm
      · exact (hT z (hZ.mem_toFinset.mp hz)).2.2.2 y ⟨hy, fun e => h e.symm⟩
    filter_upwards [(Filter.eventually_all_finset _).mpr hev] with y' hy'
    rw [Finset.sum_congr rfl hy']
    simp [hy]

end NonPolarizableAndCovers

end
