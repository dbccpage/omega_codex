import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace ArtinSchreierConstants

theorem as_kSet {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP (HE.Cl K) p]
    (c : HE.Cl K) (hc : c ∈ HE.kSet (K := K) p) :
    ∃ c' ∈ HE.kSet (K := K) p, c' ^ p - c' = c := by
  obtain ⟨n, hn, hcn⟩ := hc
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.X - Polynomial.C c) (by
    rw [Polynomial.degree_sub_C (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp [hp.out.one_lt, hp.out.pos])]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp [hp.out.one_lt, hp.out.ne_zero])
  have hroot : c' ^ p - c' = c := by
    simp [Polynomial.IsRoot] at hc'
    linear_combination hc'
  refine ⟨c', ⟨n * p, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hp.out.ne_zero), ?_⟩, hroot⟩
  have key : ∀ k : ℕ, c' ^ (p ^ k) = c' + ∑ i ∈ Finset.range k, c ^ (p ^ i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : c' ^ p = c' + c := by rw [← hroot]; ring
      rw [pow_succ, pow_mul, ih, add_pow_char, sum_pow_char, this, Finset.sum_range_succ']
      simp only [← pow_mul, ← pow_succ, pow_zero, pow_one]
      ring
  have hper : ∀ i, c ^ (p ^ (n + i)) = c ^ (p ^ i) := by
    intro i
    rw [pow_add, pow_mul, hcn]
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range (n * m), c ^ (p ^ i) =
      (m : HE.Cl K) * ∑ i ∈ Finset.range n, c ^ (p ^ i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hper2 : ∀ j i, c ^ (p ^ (n * j + i)) = c ^ (p ^ i) := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          intro i
          rw [show n * (j + 1) + i = n + (n * j + i) by ring, hper, ihj]
      have : ∑ x ∈ Finset.range n, c ^ p ^ (n * m + x) = ∑ i ∈ Finset.range n, c ^ (p ^ i) :=
        Finset.sum_congr rfl fun i _ => hper2 m i
      rw [this]; push_cast; ring
  rw [key, hsum, CharP.cast_eq_zero, zero_mul, add_zero]

end ArtinSchreierConstants
end FunctionFieldLFunctionRoots
end G
end PadicSections
