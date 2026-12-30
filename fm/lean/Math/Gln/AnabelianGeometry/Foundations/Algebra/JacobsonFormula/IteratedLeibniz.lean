import Mathlib

namespace PadicSections
namespace G

open Finset

theorem derivation_iterate_leibniz {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => ((⇑D)^[i] a * (⇑D)^[j] b)) n]
    have h2 : ∀ ij ∈ antidiagonal n, n.choose ij.2 • ((⇑D)^[ij.1 + 1] a * (⇑D)^[ij.2] b) =
        n.choose ij.1 • ((⇑D)^[ij.1 + 1] a * (⇑D)^[ij.2] b) := by
      intro ij h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
      rw [Nat.choose_symm_of_eq_add h.symm]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    rw [map_nsmul, ← smul_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    ring_nf

end G
end PadicSections
