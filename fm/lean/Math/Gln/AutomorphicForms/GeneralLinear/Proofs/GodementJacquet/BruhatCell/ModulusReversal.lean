import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction

namespace GeneralLinearForms.GodementJacquet.ModulusCharacterReversal

open Finset

section
variable {K : Type} [NormedField K] {n : ℕ}

theorem dh_eq_exp_sum_log_norm (t : Fin n → Kˣ) :
    dh t = Real.exp (∑ i : Fin n, Real.log ‖(t i).val‖ * (((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ))) := by
  rw [Real.exp_sum]
  unfold dh
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr (t i).ne_zero)]

theorem dh_comp_rev_mul_self (t : Fin n → Kˣ) : dh (t ∘ Fin.rev) * dh t = 1 := by
  rw [dh_eq_exp_sum_log_norm, dh_eq_exp_sum_log_norm, ← Real.exp_add]
  have h1 : ∑ i : Fin n, Real.log ‖((t ∘ Fin.rev) i).val‖ * (((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) =
      ∑ i : Fin n, Real.log ‖(t i).val‖ * (((n : ℝ) - 1) / 2 - ((Fin.rev i : ℕ) : ℝ)) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i => Real.log ‖(t i).val‖ * (((n : ℝ) - 1) / 2 - ((Fin.rev i : ℕ) : ℝ)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.rev_rev]
  rw [h1, ← Finset.sum_add_distrib]
  have h2 : ∀ i : Fin n, Real.log ‖(t i).val‖ * (((n : ℝ) - 1) / 2 - ((Fin.rev i : ℕ) : ℝ)) +
      Real.log ‖(t i).val‖ * (((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) = 0 := by
    intro i
    have := i.isLt
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const_zero, Real.exp_zero]

end

end GeneralLinearForms.GodementJacquet.ModulusCharacterReversal
