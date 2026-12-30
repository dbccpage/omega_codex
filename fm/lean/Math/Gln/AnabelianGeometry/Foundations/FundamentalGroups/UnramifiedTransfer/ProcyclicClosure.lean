import Mathlib

namespace PadicSections
namespace G
namespace OpenKernelCharacterClosure

open Subgroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [Group M]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem zpow_split (y : G) (e : ℕ) (he1 : 1 ≤ e) (m : ℤ) :
    ∃ j < e, ∃ q : ℤ, y ^ m = y ^ j * (y ^ e) ^ q := by
  refine ⟨(m % (e : ℤ)).toNat, ?_, m / (e : ℤ), ?_⟩
  · have h1 : m % (e : ℤ) < e := Int.emod_lt_of_pos m (by omega)
    have h0 : 0 ≤ m % (e : ℤ) := Int.emod_nonneg m (by omega)
    omega
  · have h0 : 0 ≤ m % (e : ℤ) := Int.emod_nonneg m (by omega)
    rw [← zpow_natCast y (m % (e : ℤ)).toNat, Int.toNat_of_nonneg h0, ← zpow_natCast y e,
      ← zpow_mul, ← zpow_add]
    congr 1
    have := Int.emod_add_mul_ediv m (e : ℤ)
    linarith

theorem cl_ker (H : Subgroup G) (hH : IsOpen (H : Set G)) (ch : H →* M)
    (hch : IsOpen (ch.ker : Set H)) (y : G) (e : ℕ) (he1 : 1 ≤ e) (hye : y ^ e ∈ H)
    (hmin : ∀ j, 1 ≤ j → j < e → y ^ j ∉ H) (hk : ch ⟨y ^ e, hye⟩ = 1) (g : G) (hgH : g ∈ H)
    (hg : g ∈ (Subgroup.zpowers y).topologicalClosure) : ch ⟨g, hgH⟩ = 1 := by
  classical
  set N : Subgroup G := ch.ker.map H.subtype
  have hNo : IsOpen (N : Set G) := by
    have : (N : Set G) = Subtype.val '' (ch.ker : Set H) := by
      ext x; simp [N]
    rw [this]; exact hH.isOpenMap_subtype_val _ hch
  have hNc : IsClosed (N : Set G) := N.isClosed_of_isOpen hNo
  have hyeN : y ^ e ∈ N := ⟨⟨y ^ e, hye⟩, hk, rfl⟩
  have hC : ((zpowers (y ^ e)).topologicalClosure : Set G) ⊆ N :=
    Subgroup.topologicalClosure_minimal _ ((zpowers_le).2 hyeN) hNc
  set C : Set G := ((zpowers (y ^ e)).topologicalClosure : Set G)
  set R : Set G := ⋃ j ∈ Finset.range e, (fun x => y ^ j * x) '' C
  have hRc : IsClosed R := by
    refine isClosed_biUnion_finset fun j _ => ?_
    exact (Homeomorph.mulLeft (y ^ j)).isClosedMap _ (Subgroup.isClosed_topologicalClosure _)
  have hZR : ((zpowers y : Subgroup G) : Set G) ⊆ R := by
    rintro x ⟨m, rfl⟩
    obtain ⟨j, hj, q, hq⟩ := zpow_split y e he1 m
    simp only [R, Set.mem_iUnion, Finset.mem_range, Set.mem_image]
    refine ⟨j, hj, (y ^ e) ^ q, Subgroup.le_topologicalClosure _ (zpow_mem_zpowers _ q), ?_⟩
    simpa using hq.symm
  have hgR : g ∈ R := by
    have : ((zpowers y).topologicalClosure : Set G) ⊆ R := by
      rw [Subgroup.topologicalClosure_coe]; exact closure_minimal hZR hRc
    exact this hg
  simp only [R, Set.mem_iUnion, Finset.mem_range, Set.mem_image] at hgR
  obtain ⟨j, hj, h, hhC, rfl⟩ := hgR
  have hhN := hC hhC
  have hhH : h ∈ H := Subgroup.map_subtype_le _ hhN
  have hj0 : j = 0 := by
    by_contra hne
    have hyj : y ^ j ∈ H := by
      have : y ^ j = (y ^ j * h) * h⁻¹ := by group
      rw [this]; exact H.mul_mem hgH (H.inv_mem hhH)
    exact hmin j (by omega) hj hyj
  subst hj0
  obtain ⟨x, hx, hxh⟩ := hhN
  have : (⟨y ^ 0 * h, hgH⟩ : H) = x := Subtype.ext (by simpa using hxh.symm)
  rw [this]; exact hx

end OpenKernelCharacterClosure
end G
end PadicSections
