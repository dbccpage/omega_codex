import Mathlib.Topology.Algebra.Group.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
set_option autoImplicit false
noncomputable section
open Topology Set Filter
namespace ArtinGaloisProofs.FixedPointsIso

theorem closedEmb_of_compact {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
    (j : G →+ H) (hj : Continuous j) (hinj : Function.Injective j) (B : Set G) (hB : IsCompact B)
    (V : Set H) (hV : V ∈ 𝓝 (0 : H)) (hVB : j ⁻¹' V ⊆ B) : IsClosedEmbedding j := by
  refine .of_continuous_injective_isClosedMap hj hinj ?_
  intro C hC
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨W, hW, hWV⟩ := exists_nhds_half_neg hV
  have hWx : (fun y : H => y - x) ⁻¹' W ∈ 𝓝 x := by
    have : Tendsto (fun y : H => y - x) (𝓝 x) (𝓝 0) :=
      (continuous_sub_right x).tendsto' x 0 (sub_self x)
    exact this hW
  obtain ⟨_, hy1, ⟨g0, hg0C, rfl⟩⟩ := mem_closure_iff_nhds.mp hx _ hWx
  let D : Set G := C ∩ ((fun b => g0 + b) '' B)
  have hDc : IsCompact D := (hB.image (continuous_const.add continuous_id)).inter_left hC
  have hjD : IsClosed (j '' D) := (hDc.image hj).isClosed
  have hxD : x ∈ closure (j '' D) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨_, ⟨hyt, hyW⟩, ⟨c, hcC, rfl⟩⟩ := mem_closure_iff_nhds.mp hx _ (inter_mem ht hWx)
    refine ⟨j c, hyt, c, ⟨hcC, c - g0, hVB ?_, add_sub_cancel g0 c⟩, rfl⟩
    show j (c - g0) ∈ V
    have := hWV _ hyW _ hy1
    simpa [map_sub] using this
  rw [hjD.closure_eq] at hxD
  obtain ⟨d, hd, rfl⟩ := hxD
  exact ⟨d, hd.1, rfl⟩

theorem gl_closedEmb {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (n : Type*) [Fintype n] [DecidableEq n]
    (f : A →+* B) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (Matrix.GeneralLinearGroup.map (n := n) f) := by
  have h1 : IsClosedEmbedding (f.mapMatrix : Matrix n n A →+* Matrix n n B) :=
    IsClosedEmbedding.piMap fun _ => IsClosedEmbedding.piMap fun _ => hf
  exact h1.units_map

end ArtinGaloisProofs.FixedPointsIso
