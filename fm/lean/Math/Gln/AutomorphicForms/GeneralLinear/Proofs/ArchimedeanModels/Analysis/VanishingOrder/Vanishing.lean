import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RecursiveContinuation

open Complex

namespace GeneralLinearForms.Proofs₂.VanishingOrderVanishing
open GeneralLinearForms.ArchimedeanModels

theorem cd {F : ℂ → ℂ} (h : Differentiable ℂ F) (n : ℕ) (s : ℂ) : ContDiffAt ℂ n F s := (h.contDiff (n := n)).contDiffAt

theorem main : St_van := by
  intro F F' s₀ m m' hF hF' h h'
  refine ⟨fun a ha => ?_, fun hn hn' => ?_⟩
  · rw [iteratedDeriv_fun_mul (cd hF a s₀) (cd hF' a s₀)]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hi' : i < m
    · rw [h i hi']; simp
    · rw [h' (a - i) (by have := Finset.mem_range.1 hi; omega)]; simp
  · rw [iteratedDeriv_fun_mul (cd hF _ s₀) (cd hF' _ s₀), Finset.sum_eq_single m]
    · rw [Nat.add_sub_cancel_left]
      refine mul_ne_zero (mul_ne_zero ?_ hn) hn'
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right m m')).ne'
    · intro i hi hne
      by_cases hi' : i < m
      · rw [h i hi']; simp
      · rw [h' (m + m' - i) (by have := Finset.mem_range.1 hi; omega)]; simp
    · intro hh; exact absurd (Finset.mem_range.2 (by omega)) hh

end GeneralLinearForms.Proofs₂.VanishingOrderVanishing
