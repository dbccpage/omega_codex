import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

theorem exists_eq_smul_support_subset_of_smul_eq_zero {R : Type} [CommRing R] (b a : R) (h : ∀ r, b * r = 0 → ∃ s, r = a * s)
    (f : R[X]) (hf : b • f = 0) : ∃ g : R[X], f = a • g ∧ g.support ⊆ f.support := by
  classical
  have hc : ∀ n, ∃ s, f.coeff n = a * s := by
    intro n
    apply h
    have := congrArg (fun g : R[X] => g.coeff n) hf
    simpa [coeff_smul] using this
  choose s0 hs0 using hc
  set s : ℕ → R := fun n => if f.coeff n = 0 then 0 else s0 n with hsdef
  have hs : ∀ n, f.coeff n = a * s n := by
    intro n; by_cases hn : f.coeff n = 0
    · simp [hsdef, hn]
    · simp only [hsdef, hn, if_false]; exact hs0 n
  have hs1 : ∀ n, n ∉ f.support → s n = 0 := by
    intro n hn; simp only [mem_support_iff, not_not] at hn; simp [hsdef, hn]
  have hg : ∀ n, (∑ m ∈ f.support, C (s m) * X ^ m).coeff n = s n := by
    intro n
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro hn; simp [hs1 n hn]
  refine ⟨∑ n ∈ f.support, C (s n) * X ^ n, ?_, ?_⟩
  · ext n
    rw [coeff_smul, hg, smul_eq_mul, hs]
  · intro n hn
    rw [mem_support_iff, hg] at hn
    by_contra hn'
    exact hn (hs1 n hn')

end Hzk
end G
end PadicSections
