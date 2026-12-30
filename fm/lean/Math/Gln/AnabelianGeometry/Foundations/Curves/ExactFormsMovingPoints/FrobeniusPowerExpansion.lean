import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F]

theorem frob_succ (p : ℕ) [ExpChar F p] (m : ℕ) :
    iterateFrobenius F p (m + 1) = (frobenius F p).comp (iterateFrobenius F p m) := by
  ext x
  simp only [RingHom.comp_apply, iterateFrobenius_def, frobenius_def]
  rw [pow_succ, pow_mul]

theorem exists_eq_eval_map_iterateFrobenius (p : ℕ) [ExpChar F p] (hp : 0 < p) (π : F)
    (hfr : ∀ h : F, ∃ g : Fin p → F, h = ∑ j : Fin p, g j ^ p * π ^ (j : ℕ)) :
    ∀ (m : ℕ) (h : F), ∃ Q : F[X], Q.natDegree < p ^ m ∧
      h = (Q.map (iterateFrobenius F p m)).eval π := by
  intro m
  induction m with
  | zero =>
    intro h
    refine ⟨C h, by simp, ?_⟩
    simp
  | succ m ih =>
    intro h
    obtain ⟨g, hg⟩ := hfr h
    choose Q hQ hQe using fun j : Fin p => ih (g j)
    refine ⟨∑ j : Fin p, (Q j).comp (X ^ p) * X ^ (j : ℕ), ?_, ?_⟩
    · have hpm : 0 < p ^ m := Nat.pow_pos (n := m) hp
      have hlt : p ^ (m + 1) - 1 < p ^ (m + 1) := by
        have := Nat.pow_pos (n := m + 1) hp; omega
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_) hlt
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_comp, natDegree_X_pow, natDegree_X_pow]
      have h1 : ((Q j).natDegree + 1) * p ≤ p ^ m * p := Nat.mul_le_mul_right _ (hQ j)
      have h2 : p ^ (m + 1) = p ^ m * p := pow_succ _ _
      have h3 : ((Q j).natDegree + 1) * p = (Q j).natDegree * p + p := by ring
      have := j.2
      omega
    · rw [hg, Polynomial.map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_pow,
        map_X, eval_mul, eval_comp, eval_pow, eval_pow, eval_X, frob_succ,
        ← Polynomial.map_map, eval_map, show π ^ p = frobenius F p π from (frobenius_def p π).symm,
        eval₂_at_apply, ← hQe j, frobenius_def]

end G
end PadicSections

end
