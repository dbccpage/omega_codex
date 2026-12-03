import GR002.ExactRat

/-!
# Phase-Closure Counterexample and Constructive Interval Repair

Models phase `θ ∈ 2πℚ` via its rational turn parameter `t = θ / (2π) ∈ Q`, so
`θ ∑ q_i ∈ 2πℤ` becomes `PhaseClosesAtTurn t S := ∃ k : Int, t * Q.ofInt S = Q.ofInt k`.

Proves:
1. Closure at a single rational turn `t = 1/3` (`θ = 2π/3`) does **not** imply
   `∑ q_i = 0`: `qs = [1, 1, 1]` closes with `k = 1` while `sumInt qs = 3 ≠ 0`.
2. Unit-fraction turns `t = 1/m` (`m ≠ 0`) characterize `S` by integer
   divisibility `m ∣ S`.
3. Constructive interval repair: closure across any non-degenerate rational
   interval `[a, b]` (`a < b`) forces `S = 0`.
-/

namespace GR002.PhaseClosureCounterexample

open GR002.ExactRat

def sumInt : List Int → Int
  | [] => 0
  | q :: qs => q + sumInt qs

def PhaseClosesAtTurn (t : Q) (S : Int) : Prop :=
  ∃ k : Int, t * Q.ofInt S = Q.ofInt k

/-- Counterexample (`wall/checks.py:phase_closure_counterexample`):
At `t = 1/3` (`θ = 2π/3`) and charges `[1, 1, 1]`, phase closes (`k = 1`) while `sumInt = 3 ≠ 0`. -/
theorem fixed_rational_turn_phase_closure_counterexample :
    ∃ (t : Q) (qs : List Int),
      t = (1 / 3 : Q) ∧ PhaseClosesAtTurn t (sumInt qs) ∧ sumInt qs ≠ 0 :=
  ⟨1 / 3, [1, 1, 1], rfl, ⟨1, by decide⟩, by decide⟩

/-- Exact divisibility characterization for `t = 1 / m` (`m ≠ 0`). -/
theorem unit_turn_phase_closure_iff_dvd (m : Int) (hm : m ≠ 0) (S : Int) :
    PhaseClosesAtTurn (1 / Q.ofInt m) S ↔ ∃ k : Int, S = m * k := by
  have hmQ : Q.ofInt m ≠ 0 := by
    intro h0
    exact hm (Q.ofInt_inj (by rwa [Q.ofInt_zero]))
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : Q.ofInt m * ((1 / Q.ofInt m) * Q.ofInt S) = Q.ofInt m * Q.ofInt k :=
      congrArg (Q.ofInt m * ·) hk
    have hL : Q.ofInt m * ((1 / Q.ofInt m) * Q.ofInt S) = Q.ofInt S := by
      rw [← Q.mul_assoc, Q.mul_div_cancel hmQ, Q.one_mul]
    rw [hL, ← Q.ofInt_mul] at hmul
    exact Q.ofInt_inj hmul
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [Q.ofInt_mul, Q.div_def, Q.one_mul, Q.mul_comm (Q.ofInt m) (Q.ofInt k),
      Q.mul_comm (Q.ofInt k) (Q.ofInt m), ← Q.mul_assoc, Q.inv_mul_cancel _ hmQ, Q.one_mul]

/-- Constructive interval repair: closure across any non-degenerate interval `[a, b]`
forces `S = 0`. -/
theorem interval_phase_closure_implies_zero_charge (a b : Q) (hab : a < b) (S : Int)
    (h_interval : ∀ t : Q, a ≤ t → t ≤ b → PhaseClosesAtTurn t S) :
    S = 0 := by
  by_cases hS : S = 0
  · exact hS
  · exfalso
    let u : Q := b - a
    have hu_pos : 0 < u := (Q.lt_iff_sub_pos a b).mp hab
    let M : Q := qabs (Q.ofInt S) + 1
    have hS_ne : Q.ofInt S ≠ 0 := fun h0 =>
      hS (Q.ofInt_inj (by rwa [Q.ofInt_zero]))
    have hS_abs_pos : 0 < qabs (Q.ofInt S) := by
      apply Q.pos_of_nonneg_of_ne_zero (qabs_nonneg _)
      intro h0
      exact hS_ne ((qabs_eq_zero_iff _).mp h0)
    have hM_pos : 0 < M := Q.add_pos hS_abs_pos (by decide : (0 : Q) < 1)
    let denom : Q := 1 + u * M
    have huM_nonneg : 0 ≤ u * M := Q.mul_nonneg (Q.le_of_lt hu_pos) (Q.le_of_lt hM_pos)
    have h1_le_denom : 1 ≤ denom := by
      have := Q.add_le_add_left huM_nonneg 1
      rwa [Q.add_zero] at this
    have hdenom_pos : 0 < denom := Q.lt_of_lt_of_le (by decide : (0 : Q) < 1) h1_le_denom
    have hdenom_ne : denom ≠ 0 := (Q.ne_of_gt hdenom_pos)
    let δ : Q := u / denom
    have hδ_pos : 0 < δ := Q.div_pos hu_pos hdenom_pos
    have hδ_le_u : δ ≤ u := by
      apply Q.le_of_mul_le_mul_right _ hdenom_pos
      rw [Q.div_mul_cancel hdenom_ne]
      exact Q.le_trans (by rw [Q.mul_one]; exact Q.le_refl u)
        (Q.mul_le_mul_of_nonneg_left h1_le_denom (Q.le_of_lt hu_pos))
    have ha_le : a ≤ a := Q.le_refl a
    have ha_le_b : a ≤ b := Q.le_of_lt hab
    have h_t_ge : a ≤ a + δ := by
      have := Q.add_le_add_left (Q.le_of_lt hδ_pos) a
      rwa [Q.add_zero] at this
    have h_t_le : a + δ ≤ b := by
      have := Q.add_le_add_left hδ_le_u a
      have heq : a + u = b := by dsimp [u]; rat_ring
      rwa [heq] at this
    rcases h_interval a ha_le ha_le_b with ⟨ka, hka⟩
    rcases h_interval (a + δ) h_t_ge h_t_le with ⟨kt, hkt⟩
    have hdiff : δ * Q.ofInt S = Q.ofInt (kt - ka) := by
      have h1 : (a + δ) * Q.ofInt S - a * Q.ofInt S = Q.ofInt kt - Q.ofInt ka := by
        rw [hkt, hka]
      have hL : (a + δ) * Q.ofInt S - a * Q.ofInt S = δ * Q.ofInt S := by rat_ring
      rw [hL, ← Q.ofInt_sub] at h1
      exact h1
    have h_abs_pos : 0 < qabs (Q.ofInt (kt - ka)) := by
      rw [← hdiff, qabs_mul]
      exact Q.mul_pos (by rwa [qabs_of_nonneg (Q.le_of_lt hδ_pos)]) hS_abs_pos
    have h_abs_lt : qabs (Q.ofInt (kt - ka)) < 1 := by
      rw [← hdiff, qabs_mul, qabs_of_nonneg (Q.le_of_lt hδ_pos)]
      have h_mul : u * qabs (Q.ofInt S) < denom := by
        have hlt1 : qabs (Q.ofInt S) < M := by
          dsimp [M]
          have := Q.add_pos_of_pos_of_nonneg (by decide : (0 : Q) < 1) (qabs_nonneg (Q.ofInt S))
          have hsub : 0 < (qabs (Q.ofInt S) + 1) - qabs (Q.ofInt S) := by
            have : (qabs (Q.ofInt S) + 1) - qabs (Q.ofInt S) = 1 := by rat_ring
            rw [this]; decide
          exact (Q.lt_iff_sub_pos _ _).mpr hsub
        have huM : u * qabs (Q.ofInt S) < u * M := by
          have hsub : 0 < u * M - u * qabs (Q.ofInt S) := by
            rw [← Q.mul_sub]
            exact Q.mul_pos hu_pos ((Q.lt_iff_sub_pos _ _).mp hlt1)
          exact (Q.lt_iff_sub_pos _ _).mpr hsub
        have h1lt : u * M < 1 + u * M := by
          have hsub : 0 < (1 + u * M) - u * M := by
            have : (1 + u * M) - u * M = 1 := by rat_ring
            rw [this]; decide
          exact (Q.lt_iff_sub_pos _ _).mpr hsub
        exact Q.lt_trans huM h1lt
      apply (Q.lt_iff_sub_pos _ _).mpr
      have hsub_eq : 1 - (u / denom) * qabs (Q.ofInt S) =
          (denom - u * qabs (Q.ofInt S)) / denom := by
        rw [← Q.div_self hdenom_ne, Q.div_def, Q.div_def, Q.div_def]
        rat_ring
      rw [hsub_eq]
      exact Q.div_pos ((Q.lt_iff_sub_pos _ _).mp h_mul) hdenom_pos
    have h_abs_int : qabs (Q.ofInt (kt - ka)) = Q.ofInt (iabs (kt - ka)) := by
      dsimp [iabs]
      by_cases hneg : kt - ka < 0
      · have hq : Q.ofInt (kt - ka) < 0 := by
          change (kt - ka) * 1 < 0 * 1; omega
        rw [if_pos hneg, qabs_of_nonpos (Q.le_of_lt hq), Q.ofInt_neg]
      · have hq : 0 ≤ Q.ofInt (kt - ka) := by
          change 0 * 1 ≤ (kt - ka) * 1; omega
        rw [if_neg hneg, qabs_of_nonneg hq]
    rw [h_abs_int] at h_abs_pos h_abs_lt
    exact Q.no_int_strictly_between_zero_and_one (iabs (kt - ka)) h_abs_pos h_abs_lt

end GR002.PhaseClosureCounterexample
