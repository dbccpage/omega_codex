import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.e_s3
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem cl_add (S : Submodule ℂ E) {a b : E} (ha : a ∈ closure (S : Set E)) (hb : b ∈ closure (S : Set E)) :
    a + b ∈ closure (S : Set E) := by
  rw [← Submodule.topologicalClosure_coe] at ha hb ⊢
  exact S.topologicalClosure.add_mem ha hb

theorem cl_add_eq (S : Submodule ℂ E) {a b c : E} (hc : c = a + b) (ha : a ∈ closure (S : Set E))
    (hb : b ∈ closure (S : Set E)) : c ∈ closure (S : Set E) := hc ▸ cl_add S ha hb

theorem cl_smul_eq (S : Submodule ℂ E) {a c : E} (z : ℂ) (hc : c = z • a) (ha : a ∈ closure (S : Set E)) :
    c ∈ closure (S : Set E) := by
  rw [← Submodule.topologicalClosure_coe] at ha ⊢
  rw [hc]; exact S.topologicalClosure.smul_mem z ha

theorem cl_smul (S : Submodule ℂ E) {a : E} (z : ℂ) (ha : a ∈ closure (S : Set E)) : z • a ∈ closure (S : Set E) := by
  rw [← Submodule.topologicalClosure_coe] at ha ⊢
  exact S.topologicalClosure.smul_mem z ha

theorem cl_zero (S : Submodule ℂ E) : (0 : E) ∈ closure (S : Set E) := subset_closure S.zero_mem

theorem cl_null (S : Submodule ℂ E) {a b : E} (ha : a ∈ closure (S : Set E)) (h : ‖b - a‖ = 0) :
    b ∈ closure (S : Set E) := by
  rw [Metric.mem_closure_iff] at ha ⊢
  intro ε hε
  obtain ⟨u, hu, hau⟩ := ha ε hε
  refine ⟨u, hu, ?_⟩
  calc dist b u ≤ dist b a + dist a u := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm, h, zero_add]; exact hau

theorem cl_map (S : Set E) (T : E →ₗ[ℂ] E) (C : ℝ) (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (hS : ∀ y ∈ S, T y ∈ closure (Submodule.span ℂ S : Set E)) {x : E}
    (hx : x ∈ closure (Submodule.span ℂ S : Set E)) : T x ∈ closure (Submodule.span ℂ S : Set E) := by
  have hc : Continuous T := AddMonoidHomClass.continuous_of_bound T C hT
  have hspan : ∀ y ∈ Submodule.span ℂ S, T y ∈ closure (Submodule.span ℂ S : Set E) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hS z hz
    | zero => rw [map_zero]; exact cl_zero _
    | add a b _ _ ha hb => rw [map_add]; exact cl_add _ ha hb
    | smul c a _ ha => rw [map_smul]; exact cl_smul _ c ha
  have h1 := image_closure_subset_closure_image hc ⟨x, hx, rfl⟩
  have h2 : T '' (Submodule.span ℂ S : Set E) ⊆ closure (Submodule.span ℂ S : Set E) := by
    rintro _ ⟨y, hy, rfl⟩; exact hspan y hy
  exact closure_minimal h2 isClosed_closure h1

end ArtinGaloisProofs.e_s3
