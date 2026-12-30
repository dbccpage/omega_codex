import Mathlib

namespace PadicSections
namespace G

open Polynomial Module

noncomputable def RootsOfUnityFinset {k : Type} [Field k] (N : ℕ) : Finset k := by
  classical
  exact (nthRoots N (1 : k)).toFinset

theorem mem_rootsOfUnityFinset_iff {k : Type} [Field k] {N : ℕ} (hN : 0 < N) (μ : k) :
    μ ∈ RootsOfUnityFinset N ↔ μ ^ N = 1 := by
  classical
  unfold RootsOfUnityFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]

noncomputable def WeightedEigenvalueCount {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]
    (N : ℕ) (t : k → ℂ) (Y : Submodule k M) (f : Module.End k M) : ℂ :=
  ∑ μ ∈ RootsOfUnityFinset N, (finrank k ↥(f.eigenspace μ ⊓ Y) : ℂ) * t μ

theorem end_pow_apply_of_apply_eq_smul {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]
    (f : Module.End k M) (μ : k) (v : M) (hv : f v = μ • v) (n : ℕ) :
    (f ^ n) v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]

theorem sum_map_roots_charpoly_eq_weightedEigenvalueCount {k : Type} [Field k] [IsAlgClosed k] {M : Type} [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] (N : ℕ) (hN : (N : k) ≠ 0) (f : Module.End k M)
    (hf : f ^ N = 1) (t : k → ℂ) :
    ((f.charpoly.roots).map t).sum = WeightedEigenvalueCount N t ⊤ f := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have hss : f.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ N - C 1)
    · exact (Polynomial.separable_X_pow_sub_C (1 : k) hN one_ne_zero).squarefree
    · simp [hf]
  have hfs := (Module.End.isFinitelySemisimple_iff_isSemisimple).mpr hss
  have hmult : ∀ μ, finrank k (f.eigenspace μ) = f.charpoly.rootMultiplicity μ := by
    intro μ
    rw [← hfs.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq]
  have hsub : f.charpoly.roots.toFinset ⊆ RootsOfUnityFinset N := by
    intro μ hμ
    rw [Multiset.mem_toFinset] at hμ
    rw [mem_rootsOfUnityFinset_iff hN0]
    have hpos : 0 < finrank k (f.eigenspace μ) := by
      rw [hmult, ← count_roots]
      exact Multiset.count_pos.mpr hμ
    obtain ⟨v, hvE, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp hpos)
    have hv := Module.End.mem_eigenspace_iff.mp hvE
    have h1 := end_pow_apply_of_apply_eq_smul f μ v hv N
    rw [hf, Module.End.one_apply] at h1
    by_contra hne
    have : (μ ^ N - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact hne (sub_eq_zero.mp h)
    · exact hv0 h
  unfold WeightedEigenvalueCount
  rw [Finset.sum_multiset_map_count]
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [nsmul_eq_mul, count_roots, ← hmult, inf_top_eq]
  · intro μ _ hμ
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, Nat.pos_iff_ne_zero, not_not, count_roots,
      ← hmult] at hμ
    rw [inf_top_eq, hμ]
    simp

end G
end PadicSections
