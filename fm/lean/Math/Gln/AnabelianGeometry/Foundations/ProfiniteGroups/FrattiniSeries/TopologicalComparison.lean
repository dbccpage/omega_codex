import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.AbstractSeries

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniSeriesAntitone

open AbstractGroupFrattiniSeries

theorem frattiniSeriesOfAbstractGroup_succ_le (G : Type) [Group G] (l j : ℕ) : frattiniSeriesOfAbstractGroup G l (j + 1) ≤ frattiniSeriesOfAbstractGroup G l j := by
  rw [frattiniSeriesOfAbstractGroup]
  apply Subgroup.normalClosure_le_normal
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
  · exact Subgroup.pow_mem _ hy l
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hc) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hc)

theorem frattiniSeriesOfAbstractGroup_anti (G : Type) [Group G] (l : ℕ) {i j : ℕ} (h : i ≤ j) : frattiniSeriesOfAbstractGroup G l j ≤ frattiniSeriesOfAbstractGroup G l i :=
  (antitone_nat_of_succ_le (fun n => frattiniSeriesOfAbstractGroup_succ_le G l n)) h

theorem frattiniSeries_le_abstractFrattiniSeries {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    (l : ℕ) (r : G →* H) (hr : IsOpen (r.ker : Set G)) :
    ∀ j, FrattiniFrame.frattiniSeries₂ G l j ≤ (frattiniSeriesOfAbstractGroup H l j).comap r
  | 0 => by intro x _; simp [frattiniSeriesOfAbstractGroup]
  | j + 1 => by
    have ih := frattiniSeries_le_abstractFrattiniSeries l r hr j
    rw [FrattiniFrame.frattiniSeries₂]
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
      · show r (y ^ l) ∈ frattiniSeriesOfAbstractGroup H l (j + 1)
        rw [frattiniSeriesOfAbstractGroup, map_pow]
        exact Subgroup.subset_normalClosure (Or.inl ⟨r y, ih hy, rfl⟩)
      · show r (a * c * a⁻¹ * c⁻¹) ∈ frattiniSeriesOfAbstractGroup H l (j + 1)
        rw [frattiniSeriesOfAbstractGroup]
        simp only [map_mul, map_inv]
        exact Subgroup.subset_normalClosure (Or.inr ⟨r a, ih ha, r c, ih hc, rfl⟩)
    · apply Subgroup.isClosed_of_isOpen
      exact Subgroup.isOpen_mono (MonoidHom.ker_le_comap r _) hr

end FrattiniSeriesAntitone
end G
end PadicSections
