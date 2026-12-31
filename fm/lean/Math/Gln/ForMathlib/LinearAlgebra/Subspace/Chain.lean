import Gln.ForMathlib.Compatibility02.Lemmas

open Module

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_le_succ_of_antitone {W : ℕ → Submodule K V} (antitone : Antitone W) {k : ℕ}
    (finrank_le : finrank K V ≤ k) : ∃ j ≤ k, W j ≤ W (j + 1) := by
  by_contra! drops
  have loss (j : ℕ) (hj : j ≤ k + 1) : finrank K (W j) + j ≤ finrank K V := by
    induction j with
    | zero => exact (W 0).finrank_le
    | succ j ih =>
      have lt : W (j + 1) < W j := (antitone j.le_succ).lt_of_not_ge (drops j (by omega))
      linarith [ih (by omega), finrank_lt_finrank_of_lt lt]
  linarith [loss _ le_rfl, (finrank K (W (k + 1))).zero_le]

theorem exists_succ_le_of_monotone {F : ℕ → Submodule K V} (mono : Monotone F) :
    ∃ j ≤ finrank K V, F (j + 1) ≤ F j :=
  (exists_le_succ_of_antitone
    (fun _ _ le ↦ dualAnnihilator_anti (mono le)) Subspace.dual_finrank_eq.le).imp
    fun _ ↦ .imp_right Subspace.dualAnnihilator_le_dualAnnihilator_iff.1

end Submodule
