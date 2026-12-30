import Mathlib

namespace PadicSections
namespace G
namespace ApproximateCocycles

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

abbrev J (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (l c : ℕ) : Submodule O M :=
  (Ideal.span {((l : O)) ^ c}) • (⊤ : Submodule O M)

theorem J_mono (l : ℕ) {c c' : ℕ} (h : c ≤ c') : J O M l c' ≤ J O M l c := by
  apply Submodule.smul_mono_left
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ h

theorem J_map (l c : ℕ) (f : M →ₗ[O] M) {m : M} (hm : m ∈ J O M l c) : f m ∈ J O M l c :=
  Submodule.smul_top_le_comap_smul_top _ f hm

theorem pow_smul_mem (l c : ℕ) (m : M) : ((l : O)) ^ c • m ∈ J O M l c :=
  Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

theorem top_of_open {d : ℕ} {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (H : Subgroup D) (hH : IsOpen (H : Set D)) (hxH : ∀ i, x i ∈ H) (g : D) : g ∈ H := by
  have h1 : Subgroup.closure (Set.range x) ≤ H :=
    (Subgroup.closure_le H).mpr (Set.range_subset_iff.mpr hxH)
  have h2 : IsClosed (H : Set D) := Subgroup.isClosed_of_isOpen H hH
  have h3 : closure ((Subgroup.closure (Set.range x) : Subgroup D) : Set D) ⊆ (H : Set D) :=
    closure_minimal h1 h2
  rw [hx.closure_eq] at h3
  exact h3 (Set.mem_univ g)

theorem small {d : ℕ} {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (σ : Representation O D M) (l c : ℕ) (y : D → M)
    (hy : ∀ g h, y (g * h) - y g - σ g (y h) ∈ J O M l c)
    (U : Subgroup D) (hU : IsOpen (U : Set D)) (hyU : ∀ u ∈ U, y u ∈ J O M l c)
    (hyx : ∀ i, y (x i) ∈ J O M l c) (g : D) : y g ∈ J O M l c := by
  have h1 : y 1 ∈ J O M l c := by
    have := hy 1 1
    simp only [one_mul, map_one, Module.End.one_apply, sub_self, zero_sub, neg_mem_iff] at this
    exact this
  let H : Subgroup D :=
    { carrier := {g | y g ∈ J O M l c}
      mul_mem' := by
        intro a b ha hb
        have := hy a b
        have e : y (a * b) = (y (a * b) - y a - σ a (y b)) + y a + σ a (y b) := by abel
        show y (a * b) ∈ J O M l c
        rw [e]
        exact Submodule.add_mem _ (Submodule.add_mem _ this ha) (J_map l c _ hb)
      one_mem' := h1
      inv_mem' := by
        intro a ha
        have := hy a⁻¹ a
        rw [inv_mul_cancel] at this
        have e : y a⁻¹ = y 1 - σ a⁻¹ (y a) - (y 1 - y a⁻¹ - σ a⁻¹ (y a)) := by abel
        show y a⁻¹ ∈ J O M l c
        rw [e]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 (J_map l c _ ha)) this }
  have hUH : U ≤ H := fun u hu => hyU u hu
  exact top_of_open hx H (Subgroup.isOpen_mono hUH hU) hyx g

end ApproximateCocycles
end G
end PadicSections
