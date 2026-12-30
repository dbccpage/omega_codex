import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement

namespace PadicSections
namespace G

open Filter Topology

instance finiteModuleLimit_discreteTopology {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (a : L.I) :
    DiscreteTopology (L.X a) := ⟨rfl⟩

theorem crossedHomThrough_map_one {D P Y : Type} [Group D] [Group P] [AddCommGroup Y]
    [DistribMulAction D Y] (π : P →* D) (f : P → Y) (hf : IsCrossedHomThrough π f) : f 1 = 0 := by
  have h := hf 1 1
  simpa using h

theorem crossedHom_map_inv₃ {D P Y : Type} [Group D] [Group P] [AddCommGroup Y]
    [DistribMulAction D Y] (π : P →* D) (f : P → Y) (hf : IsCrossedHomThrough π f) (x : P) :
    f x⁻¹ = -(π x⁻¹ • f x) := by
  have h := hf x⁻¹ x
  rw [inv_mul_cancel, crossedHomThrough_map_one π f hf] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem crossedHom_ext_of_topological_generators {D P Y : Type} [Group D] [Group P] [TopologicalSpace P] [AddCommGroup Y]
    [DistribMulAction D Y] [TopologicalSpace Y] [T2Space Y] (π : P →* D) (s : Set P)
    (hs : closure (Subgroup.closure s : Set P) = Set.univ) (f g : P → Y) (hf : Continuous f)
    (hg : Continuous g) (hfc : IsCrossedHomThrough π f) (hgc : IsCrossedHomThrough π g) (he : ∀ x ∈ s, f x = g x) :
    f = g := by
  let H : Subgroup P :=
    { carrier := {x | f x = g x}
      one_mem' := by
        show f 1 = g 1
        rw [crossedHomThrough_map_one π f hfc, crossedHomThrough_map_one π g hgc]
      mul_mem' := by
        intro x y hx hy
        show f (x * y) = g (x * y)
        rw [hfc, hgc, show f x = g x from hx, show f y = g y from hy]
      inv_mem' := by
        intro x hx
        show f x⁻¹ = g x⁻¹
        rw [crossedHom_map_inv₃ π f hfc, crossedHom_map_inv₃ π g hgc, show f x = g x from hx] }
  have h1 : Subgroup.closure s ≤ H := (Subgroup.closure_le H).mpr he
  have h2 : IsClosed (H : Set P) := isClosed_eq hf hg
  have h3 : closure (Subgroup.closure s : Set P) ⊆ H := closure_minimal h1 h2
  funext x
  have hx : x ∈ closure (Subgroup.closure s : Set P) := by rw [hs]; exact Set.mem_univ x
  exact h3 hx

theorem finite_continuous_crossedHom {D P Y : Type} [Group D] [Group P] [TopologicalSpace P] [AddCommGroup Y]
    [DistribMulAction D Y] [TopologicalSpace Y] [T2Space Y] [Finite Y] (π : P →* D)
    (hP : IsTopologicallyFG₂ P) (T : Set (P → Y)) (hT : ∀ f ∈ T, Continuous f ∧ IsCrossedHomThrough π f) :
    T.Finite := by
  obtain ⟨s, hsf, hs⟩ := hP
  have : Finite s := hsf.to_subtype
  refine Set.Finite.of_finite_image (f := fun f : P → Y => fun x : s => f x) (Set.toFinite _) ?_
  intro f hf g hg hfg
  exact crossedHom_ext_of_topological_generators π s hs f g (hT f hf).1 (hT g hg).1 (hT f hf).2 (hT g hg).2
    (fun x hx => congrFun hfg ⟨x, hx⟩)

theorem finiteModuleLimit_continuous_proj {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (a : L.I) :
    Continuous (L.p a) := by
  have := L.top
  rw [continuous_discrete_rng]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro m hm
  rw [← nhds_translation_add_neg m]
  refine Filter.mem_comap.mpr ⟨_, L.nhds0.mem_of_mem (i := a) trivial, ?_⟩
  intro m' hm'
  simp only [Set.mem_preimage, Set.mem_setOf_eq, map_add, map_neg] at hm'
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm ⊢
  rw [← hm]
  exact add_neg_eq_zero.mp hm'

theorem finiteModuleLimit_mem_closure_iff {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (H : Set A) (n : A) :
    n ∈ closure H ↔ ∀ a, ∃ s ∈ H, L.p a s = L.p a n := by
  constructor
  · intro hn a
    have ht : L.p a ⁻¹' {L.p a n} ∈ 𝓝 n :=
      (finiteModuleLimit_continuous_proj L a).continuousAt.preimage_mem_nhds
        ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff_nhds.mp hn _ ht
    exact ⟨s, hs2, hs1⟩
  · intro h
    have := L.top
    rw [mem_closure_iff_nhds]
    intro t ht
    rw [← nhds_translation_add_neg n] at ht
    obtain ⟨K, hK, hKt⟩ := Filter.mem_comap.mp ht
    obtain ⟨a, -, ha⟩ := L.nhds0.mem_iff.mp hK
    obtain ⟨s, hsH, hs⟩ := h a
    refine ⟨s, hKt (ha ?_), hsH⟩
    show L.p a (s + -n) = 0
    rw [map_add, map_neg, hs, add_neg_cancel]

end G
end PadicSections
