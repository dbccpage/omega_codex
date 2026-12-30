import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem exists_pow_mul_pow_eq_self_of_finite {M : Type} [Monoid M] [Finite M] (a : M) :
    ∃ n, 1 ≤ n ∧ a ^ n * a ^ n = a ^ n := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  set d := j - i with hd
  have hd1 : 1 ≤ d := by omega
  have step : ∀ m, i ≤ m → a ^ (m + d) = a ^ m := by
    intro m hm
    have : m + d = j + (m - i) := by omega
    rw [this, pow_add, ← h, ← pow_add]
    congr 1; omega
  have iter : ∀ k m, i ≤ m → a ^ (m + k * d) = a ^ m := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      rw [show m + (k + 1) * d = (m + k * d) + d by ring, step _ (by omega), ih m hm]
  refine ⟨d * (i + 1), by nlinarith, ?_⟩
  rw [← pow_add, mul_comm d (i + 1)]
  exact iter (i + 1) _ (by nlinarith)

end Hzk
end G
end PadicSections
