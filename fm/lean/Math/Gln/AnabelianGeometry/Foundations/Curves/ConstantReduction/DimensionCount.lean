import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem le_of_drop_imp_drop (a b : ℕ → ℕ) (M : ℕ)
    (ha : ∀ j, a j ≤ a (j + 1) + 1) (hb : ∀ j, b (j + 1) ≤ b j)
    (htr : ∀ j < M, a (j + 1) < a j → b (j + 1) < b j) (h0 : b 0 ≤ a 0) :
    ∀ j ≤ M, b j ≤ a j := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    by_cases hd : a (j + 1) < a j
    · have := htr j (by omega) hd
      have := ha j
      omega
    · have := hb j
      omega

theorem sub_le_sub_of_drop_imp_drop (a b : ℕ → ℕ) (N M : ℕ)
    (ha : ∀ j, a j ≤ a (j + 1) + 1) (ha' : ∀ j, a (j + 1) ≤ a j) (hb : ∀ j, b (j + 1) ≤ b j)
    (htr : ∀ j < M, a (j + 1) < a j → b (j + 1) < b j) :
    ∀ i, N + i ≤ M → (a N : ℤ) - a (N + i) ≤ (b N : ℤ) - b (N + i) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have e : N + (i + 1) = N + i + 1 := by omega
    rw [e]
    by_cases hd : a (N + i + 1) < a (N + i)
    · have h1 := htr (N + i) (by omega) hd
      have h2 := ha (N + i)
      omega
    · have h1 := ha' (N + i)
      have h2 := hb (N + i)
      omega

theorem eq_of_drop_imp_drop_of_eq_zero (a b : ℕ → ℕ) (N M : ℕ) (hNM : N ≤ M)
    (ha : ∀ j, a j ≤ a (j + 1) + 1) (ha' : ∀ j, a (j + 1) ≤ a j) (hb : ∀ j, b (j + 1) ≤ b j)
    (htr : ∀ j < M, a (j + 1) < a j → b (j + 1) < b j) (h0 : b 0 ≤ a 0) (hM : a M = 0) :
    b N = a N := by
  have h1 := le_of_drop_imp_drop a b M ha hb htr h0 N hNM
  have h2 := sub_le_sub_of_drop_imp_drop a b N M ha ha' hb htr (M - N) (by omega)
  have e : N + (M - N) = M := by omega
  rw [e, hM] at h2
  omega

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
