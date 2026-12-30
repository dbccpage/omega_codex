import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AdjoinSpanNakayama

open Polynomial

theorem adjoin_le_span {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (t : S) (G : R[X])
    (hG : G.Monic) (d : ℕ) (hd : G.natDegree ≤ d) (ht : aeval t G = 0) (s : S)
    (hs : s ∈ Algebra.adjoin R {t}) :
    s ∈ Submodule.span R (Set.range fun l : Fin d => t ^ (l : ℕ)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
  obtain ⟨g, rfl⟩ := hs
  by_cases h1 : G = 1
  · have h10 : (1 : S) = 0 := by simpa [h1] using ht
    have : (aeval t) g = 0 := by
      rw [← mul_one ((aeval t) g), h10, mul_zero]
    show aeval t g ∈ _
    rw [this]; exact Submodule.zero_mem _
  have hlt : (g %ₘ G).natDegree < d := lt_of_lt_of_le (natDegree_modByMonic_lt g hG h1) hd
  show aeval t g ∈ _
  rw [← aeval_modByMonic_eq_self_of_root ht, aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩


theorem nilpotent_nakayama {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (N : Submodule R M) (r : R)
    (k : ℕ) (hk : r ^ k = 0) (h : ∀ a : M, ∃ m ∈ N, ∃ c, a = m + r • c) (a : M) : a ∈ N := by
  have hj : ∀ j : ℕ, ∀ a : M, ∃ m ∈ N, ∃ c, a = m + r ^ j • c := by
    intro j
    induction j with
    | zero => exact fun a => ⟨0, N.zero_mem, a, by simp⟩
    | succ j ih =>
      intro a
      obtain ⟨m, hm, c, rfl⟩ := ih a
      obtain ⟨m', hm', c', rfl⟩ := h c
      refine ⟨m + r ^ j • m', N.add_mem hm (N.smul_mem _ hm'), c', ?_⟩
      rw [smul_add, add_assoc, pow_succ, mul_smul]
  obtain ⟨m, hm, c, rfl⟩ := hj k a
  rw [hk, zero_smul, add_zero]; exact hm

end AdjoinSpanNakayama
end G
end PadicSections
