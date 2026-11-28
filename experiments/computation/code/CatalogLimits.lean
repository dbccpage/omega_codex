import Computation.FaultToleranceRecurrences
import Computation.AuthorizationMachines

namespace ComputationReview

open OmegaCodex.Computation.FaultToleranceRecurrences

theorem amplification_fraction (c e : Nat → Nat) (p f k : Nat) :
    sqRec c p k * (f ^ (2 ^ k) * sqRec e 1 k) =
    sqRec e f k * (p ^ (2 ^ k) * sqRec c 1 k) := by
  rw [concv_eq_amp c p k, concv_eq_amp e f k, Nat.mul_comm]

def firstHigh : Nat → Nat
  | 0 => 4
  | _ + 1 => 1

theorem sharp_overhead_bound : firstHigh 0 = 4 ∧ ∀ k, firstHigh k ≤ 4 := by
  exact ⟨rfl, fun k => by cases k <;> simp [firstHigh]⟩

theorem tail_shift (c : Nat → Nat) (p k : Nat) :
    sqRec c p (k + 1) = sqRec (fun j => c (j + 1)) (c 0 * p ^ 2) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sqRec_succ, ih, sqRec_succ]

theorem first_high_decays :
    TendsToZero (sqRec firstHigh 1) (sqRec (fun _ => 1) 3) := by
  intro q hq
  obtain ⟨K, hK⟩ := sub_tendsToZero (C := 1) (E := 1) (P := 4) (F := 9) (by decide) q hq
  refine ⟨K + 1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    rw [tail_shift firstHigh 1 k, tail_shift (fun _ => 1) 3 k]
    exact hK k (by omega)

theorem constant_high_diverges :
    Diverges (sqRec (fun _ => 4) 1) (sqRec (fun _ => 1) 3) :=
  super_diverges (by decide)

-- Every schedule under consideration attains its sharp bound at the first level.
theorem no_threshold_classifier_from_bound (predict : Nat → Nat → Nat → Bool) :
    ¬ (∀ c : Nat → Nat, (∀ k, c k ≤ 4) → c 0 = 4 →
      (predict 4 1 3 = true ↔ TendsToZero (sqRec c 1) (sqRec (fun _ => 1) 3))) := by
  intro h
  have yes := (h firstHigh sharp_overhead_bound.2 rfl).mpr first_high_decays
  have no := (h (fun _ => 4) (fun _ => Nat.le_refl 4) rfl).mp yes
  have impossible := (tendsToZero_iff_below_threshold 4 1 1 3).mp no
  exact (by decide : ¬ (4 * 1 < 1 * 3)) impossible

-- The two products are the numerator and denominator of the retained contrast.
def retainedNum : Nat → Nat
  | 0 => 1
  | t + 1 => retainedNum t * ((t + 1) * (t + 3))

def retainedDen : Nat → Nat
  | 0 => 1
  | t + 1 => retainedDen t * ((t + 2) * (t + 2))

theorem retained_identity (t : Nat) :
    2 * (t + 1) * retainedNum t = (t + 2) * retainedDen t := by
  induction t with
  | zero => decide
  | succ t ih =>
    calc
      _ = (2 * (t + 1) * retainedNum t) * ((t + 2) * (t + 3)) := by
        change 2 * (t + 2) * (retainedNum t * ((t + 1) * (t + 3))) = _
        ac_rfl
      _ = _ := by
        rw [ih]
        change _ = (t + 3) * (retainedDen t * ((t + 2) * (t + 2)))
        ac_rfl

theorem retained_above_half (t : Nat) : retainedDen t < 2 * retainedNum t := by
  have hpos : ∀ k, 0 < retainedDen k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => exact Nat.mul_pos ih (Nat.mul_pos (by omega) (by omega))
  have h := retained_identity t
  have hlt : (t + 1) * retainedDen t < (t + 2) * retainedDen t :=
    Nat.mul_lt_mul_of_pos_right (by omega) (hpos t)
  rw [← h] at hlt
  have heq : 2 * (t + 1) * retainedNum t = (t + 1) * (2 * retainedNum t) := by ac_rfl
  rw [heq] at hlt
  exact Nat.lt_of_not_ge (fun hle => (Nat.not_le_of_gt hlt) (Nat.mul_le_mul_left _ hle))

open OmegaCodex.Computation.AuthorizationMachines.DirectTM
open OmegaCodex.Computation.AuthorizationMachines.TokenCode

private theorem symbol_canonical {n : Nat} {s : TapeSymbol}
    (h : decodeTapeSymbol n = some s) : encodeTapeSymbol s = n := by
  match n with
  | 0 | 1 => simp [decodeTapeSymbol] at h; subst s; rfl
  | _ + 2 => simp [decodeTapeSymbol] at h

private theorem move_canonical {n : Nat} {m : Move}
    (h : decodeMove n = some m) : encodeMove m = n := by
  match n with
  | 0 | 1 | 2 => simp [decodeMove] at h; subst m; rfl
  | _ + 3 => simp [decodeMove] at h

theorem accepted_rules_canonical : ∀ (xs : List Nat) (rules : List Rule),
    decodeRules xs = some rules → encodeRules rules = xs
  | [], _, h => by simp [decodeRules] at h; subst_vars; rfl
  | state :: s :: next :: w :: m :: rest, _, h => by
    simp only [decodeRules] at h
    split at h <;> try contradiction
    next hs =>
      split at h <;> try contradiction
      next hw =>
        split at h <;> try contradiction
        next hm =>
          split at h <;> try contradiction
          next hr =>
            simp only [Option.some.injEq] at h
            subst_vars
            simp only [encodeRules, encodeRule, List.cons_append, List.nil_append,
              symbol_canonical hs, symbol_canonical hw, move_canonical hm,
              accepted_rules_canonical rest _ hr]
  | [_], _, h | [_, _], _, h | [_, _, _], _, h | [_, _, _, _], _, h => by
    simp [decodeRules] at h

theorem accepted_machine_iff (xs : List Nat) (m : Machine) :
    decodeMachine xs = some m ↔ encodeMachine m = xs := by
  constructor
  · intro h
    cases xs with
    | nil => simp [decodeMachine] at h
    | cons halt rest =>
      simp only [decodeMachine] at h
      split at h <;> try contradiction
      next hr =>
        simp only [Option.some.injEq] at h
        subst m
        simp [encodeMachine, accepted_rules_canonical rest _ hr]
  · rintro rfl
    exact decodeMachine_encodeMachine m

end ComputationReview
