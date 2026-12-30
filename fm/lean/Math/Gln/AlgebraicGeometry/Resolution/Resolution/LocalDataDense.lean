import Mathlib
import Gln.AlgebraicGeometry.Resolution.Resolution.LocalData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace LocalData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSeq X}

theorem dense_preimage_smoothLocus (d : LocalData k f s) :
    Dense ((s.topMap ⁻¹ᵁ f.smoothLocus : TopologicalSpace.Opens ↥(s.top)) : Set ↥(s.top)) := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨x, hxV⟩ := hVne
  obtain ⟨i, y, hy⟩ := d.exists_chartEmbedding_eq x
  have hres := (d.isResolution i).2.2.2.1
  have hW : IsOpen (((d.chartEmbedding i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) :=
    ((d.chartEmbedding i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top))).2
  have hyW : y ∈ (((d.chartEmbedding i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) := by
    show (d.chartEmbedding i).base y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨z, hz1, hz2⟩ := dense_iff_inter_open.mp hres _ hW ⟨y, hyW⟩
  refine ⟨(d.chartEmbedding i).base z, hz1, ?_⟩
  have hmem : ((d.seq i).topMap).base z ∈ (d.cover.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [d.smoothLocus_chart i]
    exact hz2
  have hbase : (s.topMap).base ((d.chartEmbedding i).base z)
      = (d.cover.f i).base (((d.seq i).topMap).base z) := by
    have h := congrArg (fun m : (d.seq i).top ⟶ X => m.base z) (d.chartEmbedding_comp_topMap i)
    simpa using h
  show (s.topMap).base ((d.chartEmbedding i).base z) ∈ f.smoothLocus
  rw [hbase]
  exact hmem

end LocalData

end Hironaka

end
