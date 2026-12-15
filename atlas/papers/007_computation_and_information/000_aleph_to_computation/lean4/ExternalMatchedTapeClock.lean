import Nc.Tape.ProgRun

namespace ComputationReview.MatchedTapeClock.External

open Nc Finset

variable {F Γ S J : Type*} [CommRing F] [Fintype Γ] [DecidableEq Γ]
  [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

/-- The fixed-length representation needs a positive clock and enough ticks for the emitted letters. -/
theorem exists_run_at_capacity {n : ℕ} {P : Series F (Ch S J × Γ)} (hP : RatLe n P) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (mu : Letter S J Γ → Matrix Q Q F) (i e : Q),
      Fintype.card Q ≤ n + 3 ∧ ∀ (B t : ℕ) (u : J → List Γ), Bdd B P u →
        max 1 (2 * B + ∑ j, (u j).length) ≤ t → runVal mu i e t u = Nc.val B P u := by
  obtain ⟨Q, fq, dq, mu, i, e, card, runs⟩ := Nc.exists_run hP
  refine ⟨Q, fq, dq, mu, i, e, card, ?_⟩
  intro B t u bounded clock
  obtain ⟨positive, enough⟩ := max_le_iff.mp clock
  rw [runs t positive u, Nc.val]
  symm
  apply Finset.sum_subset
  · intro W hW
    rw [mem_contents] at hW
    rw [mem_filter, mem_contents]
    omega
  · intro W _ hW
    by_contra nonzero
    exact hW (mem_contents.2 (bounded W nonzero))

#print axioms exists_run_at_capacity

/-- At zero ticks the empty product reads an entry of the identity matrix. -/
theorem zero_tick_value {Q : Type*} [Fintype Q] [DecidableEq Q]
    (mu : Letter S J Γ → Matrix Q Q ℤ) (i e : Q) :
    runVal mu i e 0 (fun _ => []) = if i = e then 1 else 0 := by
  classical
  simp [runVal, Matched, emit, proj, Matrix.one_apply]

/-- A dimension-one series can already request weight two on the empty input. -/
theorem empty_weight_two :
    let P : Series ℤ (Ch Empty Empty × Bool) := (2 : ℤ) • Series.one
    let u : Empty → List Bool := fun j => nomatch j
    RatLe 1 P ∧ Bdd 0 P u ∧ Nc.val 0 P u = 2 := by
  dsimp only
  refine ⟨RatLe.one.smul 2, fun _ _ => by simp, ?_⟩
  have ht (W : Empty → List Bool) :
      tup W (fun j : Empty => (nomatch j : List Bool)) = fun _ => [] := by
    funext z
    cases z with
    | tp s _ => exact s.elim
    | inp j => exact j.elim
  have hc : contents Empty Bool 0 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro W
    exact mem_contents.mpr (by simp)
  simp only [Nc.val, hc, hat_smul, ht, hat_one]
  simp

#print axioms zero_tick_value
#print axioms empty_weight_two

end ComputationReview.MatchedTapeClock.External
