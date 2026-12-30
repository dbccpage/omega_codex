import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CyclicSubgroupClosure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def zc (g : G) : Subgroup G := (Subgroup.zpowers g).topologicalClosure

theorem mem_cyclicClosure_self (g : G) : g ∈ zc g :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)

theorem isClosed_zc (g : G) : IsClosed (zc g : Set G) := Subgroup.isClosed_topologicalClosure _

theorem zc_le_of_isClosed_of_mem {g : G} {H : Subgroup G} (hH : IsClosed (H : Set G)) (hg : g ∈ H) : zc g ≤ H :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hg) hH

theorem zpow_cover {N : ℕ} (hN : 0 < N) (g : G) (k : ℤ) :
    ∃ j < N, ∃ z ∈ zc (g ^ N), g ^ k = g ^ j * z := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨(k % (N : ℤ)).toNat, ?_, (g ^ N) ^ (k / (N : ℤ)), ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos k hN'
    have h0 := Int.emod_nonneg k hN'.ne'
    omega
  · exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _)
  · have h0 := Int.emod_nonneg k hN'.ne'
    rw [← zpow_natCast g (k % (N : ℤ)).toNat, Int.toNat_of_nonneg h0, ← zpow_natCast g N, ← zpow_mul,
      ← zpow_add]
    congr 1
    have := Int.emod_add_mul_ediv k (N : ℤ)
    linarith

theorem cover {N : ℕ} (hN : 0 < N) (g : G) {x : G} (hx : x ∈ zc g) :
    ∃ j < N, ∃ z ∈ zc (g ^ N), x = g ^ j * z := by
  let U : Set G := ⋃ j ∈ Finset.range N, (fun z => g ^ j * z) '' (zc (g ^ N) : Set G)
  have hU : IsClosed U := by
    refine isClosed_biUnion_finset fun j _ => ?_
    exact (Homeomorph.mulLeft (g ^ j)).isClosedMap _ (isClosed_zc _)
  have hsub : (Subgroup.zpowers g : Set G) ⊆ U := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, hj, z, hz, e⟩ := zpow_cover hN g k
    exact Set.mem_biUnion (Finset.mem_range.2 hj) ⟨z, hz, e.symm⟩
  have hx' : x ∈ closure (Subgroup.zpowers g : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hx
  have := closure_minimal hsub hU hx'
  obtain ⟨j, hj, z, hz, e⟩ := Set.mem_iUnion₂.1 this
  exact ⟨j, Finset.mem_range.1 hj, z, hz, e.symm⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem zpowers_image {H : Type} [Group H] (φ : G →* H) (g : G) :
    (φ : G → H) '' (Subgroup.zpowers g : Set G) = (Subgroup.zpowers (φ g) : Set H) := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, by simp [map_zpow]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨g ^ k, ⟨k, rfl⟩, by simp [map_zpow]⟩

theorem image_cyclicClosure {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : G →* H)
    (hc : Continuous φ) (hcl : IsClosedMap φ) (g : G) :
    (φ : G → H) '' (zc g : Set G) = (zc (φ g) : Set H) := by
  simp only [zc, Subgroup.topologicalClosure_coe]
  apply le_antisymm
  · rw [← zpowers_image φ g]; exact image_closure_subset_closure_image hc
  · rw [← zpowers_image φ g]
    exact closure_minimal (Set.image_mono subset_closure) (hcl _ isClosed_closure)

theorem pow_mem_cyclicClosure_pow {g c : G} (N : ℕ) (h : g ∈ zc c) : g ^ N ∈ zc (c ^ N) := by
  have hsub : (Subgroup.zpowers c : Set G) ⊆ (fun x => x ^ N) ⁻¹' (zc (c ^ N) : Set G) := by
    rintro _ ⟨k, rfl⟩
    show (c ^ k) ^ N ∈ zc (c ^ N)
    rw [← zpow_natCast (c ^ k) N, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _)
  have h' : g ∈ closure (Subgroup.zpowers c : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]; exact h
  exact closure_minimal hsub ((isClosed_zc _).preimage (continuous_pow N)) h'

theorem cyclicClosure_pow_le {g c : G} (N : ℕ) (h : g ∈ zc c) : zc (g ^ N) ≤ zc (c ^ N) :=
  zc_le_of_isClosed_of_mem (isClosed_zc _) (pow_mem_cyclicClosure_pow N h)

theorem cyclicClosure_eq_of_mem {g c : G} (h1 : g ∈ zc c) (h2 : c ∈ zc g) : zc g = zc c :=
  le_antisymm (zc_le_of_isClosed_of_mem (isClosed_zc _) h1) (zc_le_of_isClosed_of_mem (isClosed_zc _) h2)

theorem cyclicClosure_pow_eq_of_mem {g c : G} (N : ℕ) (h1 : g ∈ zc c) (h2 : c ∈ zc g) : zc (g ^ N) = zc (c ^ N) :=
  le_antisymm (cyclicClosure_pow_le N h1) (cyclicClosure_pow_le N h2)

theorem conj_continuous (f : G) : Continuous (MulAut.conj f : G →* G) :=
  (continuous_const.mul continuous_id).mul continuous_const

theorem conj_closedMap (f : G) : IsClosedMap (MulAut.conj f : G →* G) := by
  have : ((MulAut.conj f : G →* G) : G → G) = (Homeomorph.mulRight f⁻¹) ∘ (Homeomorph.mulLeft f) := by
    ext x; simp [MulAut.conj_apply]
  rw [this]
  exact (Homeomorph.mulRight f⁻¹).isClosedMap.comp (Homeomorph.mulLeft f).isClosedMap

theorem conj_image_cyclicClosure (f g : G) :
    (fun x => f * x * f⁻¹) '' (zc g : Set G) = (zc (f * g * f⁻¹) : Set G) := by
  have := image_cyclicClosure (MulAut.conj f : G →* G) (conj_continuous f) (conj_closedMap f) g
  have e : ((MulAut.conj f : G →* G) : G → G) = fun x => f * x * f⁻¹ := by
    ext x; simp [MulAut.conj_apply]
  rw [← e]
  simpa using this

end CyclicSubgroupClosure
end G
end PadicSections

end
