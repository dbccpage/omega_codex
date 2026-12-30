import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PowerSumRecurrence₂

variable {K : Type} [Field K]

lemma sum_three (s A : ℕ → K) (hA : ∀ k, 3 ≤ k → A k = 0) (n : ℕ) (hn : 3 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, s m * A (n - m) =
      s n * A 0 + s (n - 1) * A 1 + s (n - 2) * A 2 := by
  have hsub : ({n, n - 1, n - 2} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    have e1 : n - (n - 1) = 1 := by omega
    have e2 : n - (n - 2) = 2 := by omega
    rw [Nat.sub_self, e1, e2, add_assoc]
  · intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    rw [Finset.mem_Icc] at hx
    rw [hA (n - x) (by omega), mul_zero]

theorem roots [IsAlgClosed K] (S D : K) (s A : ℕ → K) (h0 : A 0 = 1) (h1 : A 1 = S) (h2 : A 2 = D)
    (hA : ∀ k, 3 ≤ k → A k = 0)
    (hN : ∀ n : ℕ, 1 ≤ n → (n : K) * A n = ∑ m ∈ Finset.Icc 1 n, s m * A (n - m)) :
    ∃ α β : K, α + β = -S ∧ α * β = D ∧ ∀ m, 1 ≤ m → -s m = α ^ m + β ^ m := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C S * Polynomial.X + Polynomial.C D).natDegree = 2 := by
    compute_degree!
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C S * Polynomial.X +
    Polynomial.C D) (Polynomial.degree_ne_of_natDegree_ne (by rw [hdeg]; norm_num))
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hα
  refine ⟨α, -S - α, by ring, by linear_combination -hα, ?_⟩
  set β := -S - α with hβ
  have hab : α * β = D := by rw [hβ]; linear_combination -hα
  have hs1 : s 1 = S := by
    have := hN 1 le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, h0, h1, Nat.cast_one,
      one_mul, mul_one] at this
    exact this.symm
  have hs2 : s 2 = 2 * D - S ^ 2 := by
    have := hN 2 (by norm_num)
    have hI : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hI, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    norm_num [h0, h1, h2, hs1] at this
    linear_combination -this
  have hs : ∀ n, 3 ≤ n → s n = -(S * s (n - 1)) - D * s (n - 2) := by
    intro n hn
    have := hN n (by omega)
    rw [sum_three s A hA n hn, hA n hn, h0, h1, h2, mul_zero] at this
    linear_combination -this
  have hp : ∀ n, α ^ (n + 2) + β ^ (n + 2) =
      -S * (α ^ (n + 1) + β ^ (n + 1)) - D * (α ^ n + β ^ n) := by
    intro n
    have hS : -S = α + β := by rw [hβ]; ring
    rw [hS, ← hab]; ring
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h | h | h
    · subst h; rw [hs1, pow_one, pow_one, hβ]; ring
    · subst h; rw [hs2, hβ]; linear_combination (-2) * hα
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rw [hs (k + 3) h]
      have e1 : k + 3 - 1 = k + 2 := rfl
      have e2 : k + 3 - 2 = k + 1 := rfl
      rw [e1, e2, show k + 3 = (k + 1) + 2 from rfl, hp (k + 1)]
      rw [← ih (k + 2) (by omega) (by omega), ← ih (k + 1) (by omega) (by omega)]
      ring

end PowerSumRecurrence₂
end G
end PadicSections
