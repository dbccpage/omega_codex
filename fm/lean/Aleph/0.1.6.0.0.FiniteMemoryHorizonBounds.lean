import Aleph.«0.1.5.0.0.ReportCapacity»

/-!
# Finite memory and single-action orbit horizon bounds

AuthorityEffect: None.

Choice-free finite memory bounds (formerly `0.1.6.0.0.Paper000Relational`):
budget prefix invariants, checked archive with refusal controls, word-fold
commutation with swap failure control, safety-gated steps, geometric word
counts, constructive pigeonhole (delegating `pigeon` to
`Aleph.ReportCapacity.fin_pigeonhole`), and the 4-state single-action orbit
horizon (`one_action_readout_agrees`).
-/

set_option autoImplicit false

namespace Aleph.FiniteMemoryHorizonBounds

def spent (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => spent cost k + cost k

theorem spending_prefix_invariant (budget cost : Nat → Nat) (L : Nat)
    (h : ∀ k, k < L → budget (k + 1) + cost k ≤ budget k) :
    ∀ k, k ≤ L → spent cost k + budget k ≤ budget 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [spent, Nat.zero_add]
    exact Nat.le_refl _
  | succ k ih =>
    intro hk
    have hp := ih (Nat.le_trans (Nat.le_succ k) hk)
    have hs := h k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    have hre :
        spent cost k + cost k + budget (k + 1) =
          spent cost k + (budget (k + 1) + cost k) := by
      calc
        spent cost k + cost k + budget (k + 1)
            = spent cost k + (cost k + budget (k + 1)) := Nat.add_assoc _ _ _
        _ = spent cost k + (budget (k + 1) + cost k) := by
              rw [Nat.add_comm (cost k) (budget (k + 1))]
    have hsum :
        spent cost k + (budget (k + 1) + cost k) ≤ spent cost k + budget k :=
      Nat.add_le_add_left hs (spent cost k)
    have hleft :
        spent cost (k + 1) + budget (k + 1) ≤ spent cost k + budget k := by
      change spent cost k + cost k + budget (k + 1) ≤ spent cost k + budget k
      rw [hre]
      exact hsum
    exact Nat.le_trans hleft hp

theorem unit_spending (k : Nat) : spent (fun _ => 1) k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change spent (fun _ => 1) k + 1 = k + 1
    rw [ih]

theorem refinement_prefix_bound (n L : Nat) (pairs : Nat → Nat)
    (h0 : pairs 0 ≤ n * n)
    (hstep : ∀ k, k < L → pairs (k + 1) + 1 ≤ pairs k) :
    L + pairs L ≤ n * n ∧ L ≤ n * n := by
  have h := spending_prefix_invariant pairs (fun _ => 1) L hstep L (Nat.le_refl L)
  rw [unit_spending] at h
  exact ⟨Nat.le_trans h h0, Nat.le_trans (Nat.le_add_right L (pairs L)) (Nat.le_trans h h0)⟩

theorem lift_prefix_bound (L : Nat) (budget : Nat → Nat)
    (hdrop : ∀ k, k < L → budget (k + 1) < budget k) :
    L + budget L ≤ budget 0 ∧ L ≤ budget 0 := by
  have hs : ∀ k, k < L → budget (k + 1) + 1 ≤ budget k := by
    intro k hk
    exact Nat.succ_le_of_lt (hdrop k hk)
  have h := spending_prefix_invariant budget (fun _ => 1) L hs L (Nat.le_refl L)
  rw [unit_spending] at h
  exact ⟨h, Nat.le_trans (Nat.le_add_right L (budget L)) h⟩

theorem interleaved_lift_event_bound (L : Nat) (budget : Nat → Nat) (lift : Nat → Bool)
    (hmono : ∀ k, k < L → budget (k + 1) ≤ budget k)
    (hdrop : ∀ k, k < L → lift k = true → budget (k + 1) < budget k) :
    spent (fun k => if lift k then 1 else 0) L + budget L ≤ budget 0 := by
  have hstep : ∀ k, k < L →
      budget (k + 1) + (if lift k then 1 else 0) ≤ budget k := by
    intro k hk
    cases hlift : lift k with
    | false =>
      have hm := hmono k hk
      change budget (k + 1) + 0 ≤ budget k
      rw [Nat.add_zero]
      exact hm
    | true =>
      exact Nat.succ_le_of_lt (hdrop k hk hlift)
  exact spending_prefix_invariant budget (fun k => if lift k then 1 else 0) L hstep L (Nat.le_refl L)

theorem no_total_budget_drop (budget : Nat → Nat)
    (h : ∀ k, budget (k + 1) < budget k) : False := by
  have hL := (lift_prefix_bound (budget 0 + 1) budget (fun k _ => h k)).2
  exact Nat.not_succ_le_self (budget 0) hL

theorem no_total_refinement_drop (n : Nat) (pairs : Nat → Nat)
    (h0 : pairs 0 ≤ n * n)
    (h : ∀ k, pairs (k + 1) + 1 ≤ pairs k) : False := by
  have hL := (refinement_prefix_bound n (n * n + 1) pairs h0 (fun k _ => h k)).2
  exact Nat.not_succ_le_self (n * n) hL

def rowAgrees (p q : Bool × Bool) : Bool :=
  p.1 != q.1 || p.2 == q.2

def labelsAgree (rows : List (Bool × Bool)) : Bool :=
  rows.all fun p => rows.all fun q => rowAgrees p q

def Compatible (rows : List (Bool × Bool)) : Prop :=
  ∀ p ∈ rows, ∀ q ∈ rows, p.1 = q.1 → p.2 = q.2

theorem rowAgrees_iff (p q : Bool × Bool) :
    rowAgrees p q = true ↔ (p.1 = q.1 → p.2 = q.2) := by
  cases p using Prod.casesOn with
  | mk p1 p2 =>
    cases q using Prod.casesOn with
    | mk q1 q2 =>
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> decide

theorem labelsAgree_compatible (rows : List (Bool × Bool))
    (h : labelsAgree rows = true) : Compatible rows := by
  intro p hp q hq hpq
  have h1 := (List.all_eq_true (l := rows) (p := fun r => rows.all fun s => rowAgrees r s)).mp h p hp
  have h2 := (List.all_eq_true (l := rows) (p := fun s => rowAgrees p s)).mp h1 q hq
  exact (rowAgrees_iff p q).mp h2 hpq

def appendChecked (old fresh : List (Bool × Bool)) : Option (List (Bool × Bool)) :=
  if labelsAgree (old ++ fresh) = true then some (old ++ fresh) else none

theorem accepted_append_compatible (old fresh next : List (Bool × Bool))
    (h : appendChecked old fresh = some next) : Compatible next := by
  unfold appendChecked at h
  split at h
  · next hagree =>
    injection h with heq
    subst heq
    exact labelsAgree_compatible (old ++ fresh) hagree
  · next =>
    cases h

theorem accepted_append_retains (old fresh next : List (Bool × Bool))
    (h : appendChecked old fresh = some next) :
    ∀ entry ∈ old, entry ∈ next := by
  unfold appendChecked at h
  split at h
  · next =>
    injection h with heq
    subst heq
    intro entry hentry
    exact List.mem_append_left fresh hentry
  · next =>
    cases h

def recallChecked (rows : List (Bool × Bool)) (label candidate : Bool) : Option Bool :=
  if rows.any (fun p => p.1 == label && p.2 == candidate) &&
      rows.all (fun p => p.1 != label || p.2 == candidate) then
    some candidate
  else
    none

theorem any_true_mem {α : Type} (pred : α → Bool) :
    (rows : List α) → rows.any pred = true → ∃ p, p ∈ rows ∧ pred p = true
  | [], h => by simp [List.any] at h
  | a :: rest, h => by
    unfold List.any at h
    cases hpa : pred a
    · have hrest : rest.any pred = true := by simpa [hpa] using h
      rcases any_true_mem pred rest hrest with ⟨p, hp, hpred⟩
      exact ⟨p, List.Mem.tail a hp, hpred⟩
    · exact ⟨a, List.Mem.head rest, hpa⟩

theorem head_bit_stable (label a2 candidate : Bool)
    (h : (label != label || a2 == candidate) = true) : a2 = candidate := by
  cases label <;> cases a2 <;> cases candidate
  · rfl
  · simp at h
  · simp at h
  · rfl
  · rfl
  · simp at h
  · simp at h
  · rfl

theorem all_label_stable (label candidate : Bool) :
    (rows : List (Bool × Bool)) → rows.all (fun p => p.1 != label || p.2 == candidate) = true →
      (q : Bool × Bool) → q ∈ rows → q.1 = label → q.2 = candidate
  | [], _, _, hq, _ => by cases hq
  | a :: rest, h, q, hq, hq1 => by
    unfold List.all at h
    have hhead : (a.1 != label || a.2 == candidate) = true := by
      cases flag : (a.1 != label || a.2 == candidate)
      · simp [flag] at h
      · rfl
    have hrest : rest.all (fun p => p.1 != label || p.2 == candidate) = true := by
      cases flag : rest.all (fun p => p.1 != label || p.2 == candidate)
      · simp [flag] at h
      · rfl
    cases hq with
    | head =>
      rw [hq1] at hhead
      exact head_bit_stable label a.2 candidate hhead
    | tail _ hmem =>
      exact all_label_stable label candidate rest hrest q hmem hq1

theorem accepted_recall_sound (rows : List (Bool × Bool)) (label candidate value : Bool)
    (h : recallChecked rows label candidate = some value) :
    (label, value) ∈ rows ∧ ∀ p ∈ rows, p.1 = label → p.2 = value := by
  unfold recallChecked at h
  split at h
  · next hcond =>
    injection h with hv
    subst hv
    have hany : rows.any (fun p => p.1 == label && p.2 == candidate) = true := by
      cases hflag : rows.any (fun p => p.1 == label && p.2 == candidate)
      · simp [hflag] at hcond
      · rfl
    have hall : rows.all (fun p => p.1 != label || p.2 == candidate) = true := by
      cases hflag : rows.all (fun p => p.1 != label || p.2 == candidate)
      · simp [hflag] at hcond
      · rfl
    rcases any_true_mem (fun p => p.1 == label && p.2 == candidate) rows hany with ⟨p, hp, hpbool⟩
    have hpeq : p = (label, candidate) := by
      cases p with
      | mk p1 p2 =>
        cases p1 <;> cases p2 <;> cases label <;> cases candidate <;> simp_all
    refine ⟨?_, all_label_stable label candidate rows hall⟩
    rw [hpeq] at hp
    exact hp
  · next =>
    cases h


theorem conflicting_append_refused :
    appendChecked [(false, false)] [(false, true)] = none := by
  decide

theorem stale_recall_refused :
    recallChecked [(false, false), (false, true)] false false = none := by
  decide

def runWord {X A : Type} (step : X → A → X) (x : X) : List A → X
  | [] => x
  | a :: rest => runWord step (step x a) rest

theorem run_updates_commute {X A M : Type} (step : X → A → X)
    (memory : X → M) (update : M → A → M)
    (commutes : ∀ x a, memory (step x a) = update (memory x) a)
    (x : X) (w : List A) :
    memory (runWord step x w) = runWord update (memory x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a rest ih =>
    change memory (runWord step (step x a) rest) =
      runWord update (update (memory x) a) rest
    rw [ih (step x a), commutes]

def swap (x : Bool × Bool) (act : Bool) : Bool × Bool :=
  if act then (x.2, x.1) else x

def encode (x : Bool × Bool) : Bool × Bool :=
  (x.2, x.1)

theorem pair_memory_commutes (x : Bool × Bool) (a : Bool) :
    encode (swap x a) = swap (encode x) a := by
  cases a <;> rfl

theorem pair_memory_preserves_all_words (x : Bool × Bool) (w : List Bool) :
    (runWord swap x w).1 = (runWord swap (encode x) w).2 := by
  have h := congrArg Prod.snd
    (run_updates_commute swap encode swap pair_memory_commutes x w)
  simpa [encode] using h

theorem first_bit_memory_fails_after_swap :
    (false, false).1 = (false, true).1 ∧
      (swap (false, false) true).1 ≠ (swap (false, true) true).1 := by
  decide

def gated {X A : Type} (safe : X → Bool) (step : X → A → X) (x : X) (a : A) : X :=
  if safe (step x a) then step x a else x

theorem gated_preserves {X A : Type} (safe : X → Bool) (step : X → A → X)
    (x : X) (a : A) (hx : safe x = true) :
    safe (gated safe step x a) = true := by
  unfold gated
  split
  · next h => exact h
  · next => exact hx

theorem gated_run_preserves {X A : Type} (safe : X → Bool) (step : X → A → X)
    (x : X) (w : List A) (hx : safe x = true) :
    safe (runWord (gated safe step) x w) = true := by
  induction w generalizing x with
  | nil => exact hx
  | cons a rest ih =>
    exact ih (gated safe step x a) (gated_preserves safe step x a hx)

def admissible (x : Bool × Bool) : Bool :=
  !(x.1 && x.2)

def overwrite (_x a : Bool × Bool) : Bool × Bool :=
  a

theorem unsafe_overwrite_is_blocked :
    gated admissible overwrite (false, false) (true, true) = (false, false) := by
  decide

theorem concrete_gate_preserves_every_word (w : List (Bool × Bool)) :
    admissible (runWord (gated admissible overwrite) (false, false) w) = true :=
  gated_run_preserves admissible overwrite (false, false) w rfl

def atIdx (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

def classCount (keys : List Nat) : Nat :=
  (keys.foldl (fun seen k => if seen.contains k then seen else seen ++ [k]) []).length

def pairKey (labels act : List Nat) (i : Nat) : Nat :=
  atIdx labels i * 4 + atIdx labels (atIdx act i)

def refinedKeys (labels act : List Nat) : List Nat :=
  (List.range 4).map (pairKey labels act)

def readoutKeys : List Nat :=
  [0, 0, 1, 1]

def identAct : List Nat :=
  [0, 1, 2, 3]

def permAct : List Nat :=
  [0, 2, 1, 3]

theorem identity_future_classes_two :
    classCount (refinedKeys readoutKeys identAct) = 2 := by
  decide

theorem perm_future_classes_four :
    classCount (refinedKeys readoutKeys permAct) = 4 := by
  decide

theorem perm_word_separates_zero_one :
    atIdx readoutKeys 0 = atIdx readoutKeys 1 ∧
      atIdx readoutKeys (atIdx permAct 0) ≠ atIdx readoutKeys (atIdx permAct 1) := by
  decide

def fixedLengthBits (classes : Nat) : Nat :=
  Nat.log2 (classes - 1) + 1

theorem identity_bits_one : fixedLengthBits 2 = 1 := by
  decide

theorem perm_bits_two : fixedLengthBits 4 = 2 := by
  decide

def sumPow (n : Nat) : Nat :=
  (List.range n).foldl (fun s k => s + 2 ^ k) 0

theorem sumPow_succ (n : Nat) : sumPow (n + 1) = sumPow n + 2 ^ n := by
  unfold sumPow
  rw [List.range_succ, List.foldl_append]
  rfl

theorem add_sub_one_comm (a b : Nat) (h : 1 ≤ a) : a - 1 + b = a + b - 1 := by
  calc
    a - 1 + b = b + (a - 1) := Nat.add_comm _ _
    _ = b + a - 1 := (Nat.add_sub_assoc h b).symm
    _ = a + b - 1 := by rw [Nat.add_comm b a]

theorem two_pow_succ_sum (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_two]

theorem one_le_two_pow (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [two_pow_succ_sum]
    exact Nat.le_trans ih (Nat.le_add_right (2 ^ n) (2 ^ n))

theorem sumPow_eq (n : Nat) : sumPow n = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPow_succ, ih, add_sub_one_comm (2 ^ n) (2 ^ n) (one_le_two_pow n)]
    rw [Eq.symm (two_pow_succ_sum n)]


theorem bool_words_le_six_eq_127 : sumPow 7 = 127 := by
  rw [sumPow_eq]

theorem replicate_length (n : Nat) : (List.replicate n false).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate, ih]

theorem bool_histories_unbounded (n : Nat) : ∃ w : List Bool, w.length = n :=
  ⟨List.replicate n false, replicate_length n⟩

theorem comparison_class_size : 16 * 256 * 16 = 65536 := by
  decide

def findHit (f : Nat → Nat) (target fuel : Nat) : Option Nat :=
  match fuel with
  | 0 => if f 0 = target then some 0 else none
  | fuel + 1 => if f (fuel + 1) = target then some (fuel + 1) else findHit f target fuel

theorem findHit_some (f : Nat → Nat) (target : Nat) :
    (fuel i : Nat) → findHit f target fuel = some i → i ≤ fuel ∧ f i = target
  | 0, i, h => by
      unfold findHit at h
      split at h
      · next heq =>
          cases h
          exact ⟨Nat.le_refl _, heq⟩
      · cases h
  | fuel + 1, i, h => by
      unfold findHit at h
      split at h
      · next heq =>
          cases h
          exact ⟨Nat.le_refl _, heq⟩
      · next _ =>
          have hrec := findHit_some f target fuel i h
          exact ⟨Nat.le_succ_of_le hrec.1, hrec.2⟩

theorem findHit_none (f : Nat → Nat) (target : Nat) :
    (fuel : Nat) → findHit f target fuel = none → ∀ i, i ≤ fuel → f i ≠ target
  | 0, h => by
      intro i hi hfi
      have hz : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hz
      simp [findHit, hfi] at h
  | fuel + 1, h => by
      intro i hi hfi
      unfold findHit at h
      split at h
      · next => cases h
      · next htop =>
          if heq : i = fuel + 1 then
            subst heq
            exact htop hfi
          else
            have hlt : i < fuel + 1 := Nat.lt_of_le_of_ne hi heq
            exact findHit_none f target fuel h i (Nat.le_of_lt_succ hlt) hfi

def findPair (f : Nat → Nat) (j : Nat) : Option (Nat × Nat) :=
  match j with
  | 0 => none
  | j + 1 =>
      match findHit f (f (j + 1)) j with
      | some i => some (i, j + 1)
      | none => findPair f j

theorem findPair_some (f : Nat → Nat) :
    (j : Nat) → (p : Nat × Nat) → findPair f j = some p →
      p.1 < p.2 ∧ p.2 ≤ j ∧ f p.1 = f p.2
  | 0, p, h => by
      unfold findPair at h
      cases h
  | j + 1, p, h => by
      unfold findPair at h
      split at h
      · next i hi =>
          cases h
          have hrec := findHit_some f (f (j + 1)) j i hi
          exact ⟨Nat.lt_succ_of_le hrec.1, Nat.le_refl _, hrec.2⟩
      · next _ =>
          have hrec := findPair_some f j p h
          exact ⟨hrec.1, Nat.le_succ_of_le hrec.2.1, hrec.2.2⟩

theorem findPair_none_distinct (f : Nat → Nat) :
    (j a b : Nat) → findPair f j = none → a ≤ j → b ≤ j → a < b → f a ≠ f b
  | 0, a, b, _, _, hb, hab => by
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb
      subst hb0
      exact False.elim (Nat.not_lt_zero a hab)
  | j + 1, a, b, h, ha, hb, hab => by
      unfold findPair at h
      split at h
      · next => cases h
      · next hmiss =>
          intro heq
          if hbTop : b = j + 1 then
            subst hbTop
            exact findHit_none f (f (j + 1)) j hmiss a (Nat.le_of_lt_succ hab) heq
          else
            have hbLe : b ≤ j := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hb hbTop)
            have haLe : a ≤ j := Nat.le_trans (Nat.le_of_lt hab) hbLe
            exact findPair_none_distinct f j a b h haLe hbLe hab heq

theorem findPair_none_inj (f : Nat → Nat) (j : Nat) (h : findPair f j = none)
    (a b : Nat) (ha : a ≤ j) (hb : b ≤ j) (heq : f a = f b) : a = b := by
  if hab : a < b then
    exact absurd heq (findPair_none_distinct f j a b h ha hb hab)
  else if hba : b < a then
    exact absurd (Eq.symm heq) (findPair_none_distinct f j b a h hb ha hba)
  else
    exact Nat.le_antisymm (Nat.le_of_not_lt hba) (Nat.le_of_not_lt hab)

def squeeze (hole v : Nat) : Nat :=
  if v < hole then v else v - 1

theorem squeeze_lt (hole v m : Nat) (hv : v ≤ m) (hh : hole ≤ m) (hne : v ≠ hole) :
    squeeze hole v < m := by
  if hm : m = 0 then
    subst hm
    exact absurd ((Nat.eq_zero_of_le_zero hv).trans (Eq.symm (Nat.eq_zero_of_le_zero hh))) hne
  else if hlt : v < hole then
    unfold squeeze
    simp [hlt]
    exact Nat.lt_of_lt_of_le hlt hh
  else
    have hgt : hole < v := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
    unfold squeeze
    simp [hlt]
    have hvpos : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le hole) hgt
    have hstep : v - 1 < v := Nat.sub_lt_of_pos_le (Nat.zero_lt_one) (Nat.succ_le_of_lt hvpos)
    exact Nat.lt_of_lt_of_le hstep hv

theorem squeeze_inj (hole a b : Nat) (ha : a ≠ hole) (hb : b ≠ hole)
    (hs : squeeze hole a = squeeze hole b) : a = b := by
  unfold squeeze at hs
  if haL : a < hole then
    if hbL : b < hole then
      simp [haL, hbL] at hs
      exact hs
    else
      simp [haL, hbL] at hs
      have hbgt : hole < b := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hbL) (Ne.symm hb)
      have hle : hole ≤ b - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hbgt)
      rw [Eq.symm hs] at hle
      exact absurd hle (Nat.not_le_of_gt haL)
  else if hbL : b < hole then
    simp [haL, hbL] at hs
    have hagt : hole < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt haL) (Ne.symm ha)
    have hle : hole ≤ a - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hagt)
    rw [hs] at hle
    exact absurd hle (Nat.not_le_of_gt hbL)
  else
    simp [haL, hbL] at hs
    have haPos : 0 < a :=
      Nat.lt_of_le_of_lt (Nat.zero_le hole) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt haL) (Ne.symm ha))
    have hbPos : 0 < b :=
      Nat.lt_of_le_of_lt (Nat.zero_le hole) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hbL) (Ne.symm hb))
    have h1 : a - 1 + 1 = b - 1 + 1 := by rw [hs]
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt haPos)] at h1
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hbPos)] at h1
    exact h1

theorem findPair_hits (n : Nat) :
    (f : Nat → Nat) → (∀ i, i ≤ n → f i < n) → findPair f n ≠ none := by
  induction n with
  | zero =>
      intro f hbound _
      exact Nat.not_lt_zero _ (hbound 0 (Nat.le_refl _))
  | succ n ih =>
      intro f hbound h
      unfold findPair at h
      split at h
      · next => cases h
      · next hmiss =>
          have hholeLt : f (n + 1) < n + 1 := hbound (n + 1) (Nat.le_refl _)
          have hholeLe : f (n + 1) ≤ n := Nat.le_of_lt_succ hholeLt
          have hprev := findHit_none f (f (n + 1)) n hmiss
          let hole := f (n + 1)
          let g := fun i => squeeze hole (f i)
          have hgbound : ∀ i, i ≤ n → g i < n := by
            intro i hi
            have hfiLt : f i < n + 1 := hbound i (Nat.le_succ_of_le hi)
            exact squeeze_lt hole (f i) n (Nat.le_of_lt_succ hfiLt) hholeLe (hprev i hi)
          have hghits := ih g hgbound
          have gnone : findPair g n = none := by
            cases hg : findPair g n with
            | none => rfl
            | some p =>
                exfalso
                have hrec := findPair_some g n p hg
                have haLe : p.1 ≤ n := Nat.le_trans (Nat.le_of_lt hrec.1) hrec.2.1
                have hbLe : p.2 ≤ n := hrec.2.1
                have hfeq : f p.1 = f p.2 :=
                  squeeze_inj hole (f p.1) (f p.2) (hprev p.1 haLe) (hprev p.2 hbLe) hrec.2.2
                have hid : p.1 = p.2 := findPair_none_inj f n h p.1 p.2 haLe hbLe hfeq
                exact Nat.ne_of_lt hrec.1 hid
          exact hghits gnone

theorem pigeon (n : Nat) (f : Nat → Nat) (hbound : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  let g : Fin (n + 1) → Fin n := fun i => ⟨f i.val, hbound i.val (Nat.le_of_lt_succ i.isLt)⟩
  obtain ⟨a, b, hne, heq⟩ := Aleph.ReportCapacity.fin_pigeonhole g
  have hfeq : f a.val = f b.val := congrArg Fin.val heq
  rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
  · exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hfeq⟩
  · exact ⟨b.val, a.val, hgt, Nat.le_of_lt_succ a.isLt, hfeq.symm⟩

theorem seventeen_into_sixteen (f : Nat → Nat) (hbound : ∀ i, i ≤ 16 → f i < 16) :
    ∃ i j, i < j ∧ j ≤ 16 ∧ f i = f j :=
  pigeon 16 f hbound

def iter (step : Nat → Nat) (x k : Nat) : Nat :=
  match k with
  | 0 => x
  | k + 1 => step (iter step x k)

theorem iter_add (step : Nat → Nat) (x i : Nat) :
    (j : Nat) → iter step x (i + j) = iter step (iter step x i) j
  | 0 => rfl
  | j + 1 => by
      unfold iter
      exact congrArg step (iter_add step x i j)

theorem iter_closed (step : Nat → Nat) (h : ∀ n, n < 4 → step n < 4) (x : Nat) (hx : x < 4) :
    (k : Nat) → iter step x k < 4
  | 0 => hx
  | k + 1 => h _ (iter_closed step h x hx k)

def pairCode (a b : Nat) : Nat := 4 * a + b

theorem pair_sum_lt (a b : Nat) (ha : a < 4) (hb : b < 4) : pairCode a b < 16 := by
  unfold pairCode
  have h1 : 4 * a + b ≤ 4 * a + 3 := Nat.add_le_add_left (Nat.le_of_lt_succ hb) (4 * a)
  have h2 : 4 * a + 3 < 4 * a + 4 := Nat.add_lt_add_left (by decide : (3 : Nat) < 4) (4 * a)
  have h3 : 4 * a + 4 = 4 * (a + 1) := by rw [Nat.mul_succ]
  have h4 : 4 * (a + 1) ≤ 4 * 4 := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt ha)
  have hlt : 4 * a + b < 4 * (a + 1) := by
    have hstep : 4 * a + b < 4 * a + 4 := Nat.lt_of_le_of_lt h1 h2
    rw [h3] at hstep
    exact hstep
  have hlt2 : 4 * a + b < 4 * 4 := Nat.lt_of_lt_of_le hlt h4
  have h16 : 4 * 4 = 16 := by decide
  rw [h16] at hlt2
  exact hlt2

theorem code_components (a b : Nat) (_ha : a < 4) (hb : b < 4) :
    pairCode a b / 4 = a ∧ pairCode a b % 4 = b := by
  unfold pairCode
  constructor
  · rw [Nat.add_comm (4 * a) b]
    rw [Nat.add_mul_div_left b a (by decide : 0 < 4)]
    rw [Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm (4 * a) b]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hb

theorem index_shift (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) :
    i + (k - j) + (j - i) = k := by
  have hcomm : i + (k - j) + (j - i) = i + (j - i) + (k - j) := by
    rw [Nat.add_assoc, Nat.add_comm (k - j) (j - i)]
    rw [Eq.symm (Nat.add_assoc i (j - i) (k - j))]
  rw [hcomm, Nat.add_sub_of_le hij]
  exact Nat.add_sub_of_le hjk

theorem one_action_readout_agrees
    (step : Nat → Nat) (lab : Nat → Nat)
    (hstep : ∀ n, n < 4 → step n < 4)
    (x y : Nat) (hx : x < 4) (hy : y < 4)
    (h17 : ∀ t, t ≤ 16 → lab (iter step x t) = lab (iter step y t)) :
    ∀ k, lab (iter step x k) = lab (iter step y k) := by
  let code := fun t => pairCode (iter step x t) (iter step y t)
  have hbound : ∀ t, t ≤ 16 → code t < 16 := by
    intro t _
    exact pair_sum_lt _ _ (iter_closed step hstep x hx t) (iter_closed step hstep y hy t)
  have ⟨i, j, hij, hj, hcode⟩ := seventeen_into_sixteen code hbound
  have hxeq : iter step x i = iter step x j := by
    have hxi := iter_closed step hstep x hx i
    have hyi := iter_closed step hstep y hy i
    have hxj := iter_closed step hstep x hx j
    have hyj := iter_closed step hstep y hy j
    have hci := code_components (iter step x i) (iter step y i) hxi hyi
    have hcj := code_components (iter step x j) (iter step y j) hxj hyj
    unfold code at hcode
    rw [Eq.symm hci.1, Eq.symm hcj.1, hcode]
  have hyeq : iter step y i = iter step y j := by
    have hxi := iter_closed step hstep x hx i
    have hyi := iter_closed step hstep y hy i
    have hxj := iter_closed step hstep x hx j
    have hyj := iter_closed step hstep y hy j
    have hci := code_components (iter step x i) (iter step y i) hxi hyi
    have hcj := code_components (iter step x j) (iter step y j) hxj hyj
    unfold code at hcode
    rw [Eq.symm hci.2, Eq.symm hcj.2, hcode]
  have hdpos : 0 < j - i := Nat.sub_pos_of_lt hij
  intro k
  exact Nat.strongRecOn (motive := fun k => lab (iter step x k) = lab (iter step y k)) k
    (fun k ih => by
      if hk : k ≤ 16 then
        exact h17 k hk
      else
        have hjk : j ≤ k := Nat.le_trans hj (Nat.le_of_lt (Nat.lt_of_not_le hk))
        have hdle : j - i ≤ k := Nat.le_trans (Nat.sub_le _ _) hjk
        have hlt : k - (j - i) < k := Nat.sub_lt_of_pos_le hdpos hdle
        have hred (z : Nat) (hzeq : iter step z i = iter step z j) :
            iter step z k = iter step z (k - (j - i)) := by
          have hadd : iter step z (j + (k - j)) = iter step z (i + (k - j)) := by
            rw [iter_add step z j (k - j), iter_add step z i (k - j), hzeq]
          have hsumj : j + (k - j) = k := Nat.add_sub_of_le hjk
          have hshift : i + (k - j) + (j - i) = k :=
            index_shift i j k (Nat.le_of_lt hij) hjk
          have hcut : i + (k - j) = k - (j - i) := by
            have hsub : i + (k - j) + (j - i) - (j - i) = k - (j - i) := by rw [hshift]
            rw [Nat.add_sub_cancel] at hsub
            exact hsub
          rw [hsumj] at hadd
          rw [hcut] at hadd
          exact hadd
        rw [hred x hxeq, hred y hyeq]
        exact ih (k - (j - i)) hlt)
end Aleph.FiniteMemoryHorizonBounds

/-! ## Public theorem axiom census -/

#print axioms Aleph.FiniteMemoryHorizonBounds.accepted_append_compatible
#print axioms Aleph.FiniteMemoryHorizonBounds.accepted_append_retains
#print axioms Aleph.FiniteMemoryHorizonBounds.accepted_recall_sound
#print axioms Aleph.FiniteMemoryHorizonBounds.add_sub_one_comm
#print axioms Aleph.FiniteMemoryHorizonBounds.all_label_stable
#print axioms Aleph.FiniteMemoryHorizonBounds.any_true_mem
#print axioms Aleph.FiniteMemoryHorizonBounds.bool_histories_unbounded
#print axioms Aleph.FiniteMemoryHorizonBounds.bool_words_le_six_eq_127
#print axioms Aleph.FiniteMemoryHorizonBounds.code_components
#print axioms Aleph.FiniteMemoryHorizonBounds.comparison_class_size
#print axioms Aleph.FiniteMemoryHorizonBounds.concrete_gate_preserves_every_word
#print axioms Aleph.FiniteMemoryHorizonBounds.conflicting_append_refused
#print axioms Aleph.FiniteMemoryHorizonBounds.findHit_none
#print axioms Aleph.FiniteMemoryHorizonBounds.findHit_some
#print axioms Aleph.FiniteMemoryHorizonBounds.findPair_hits
#print axioms Aleph.FiniteMemoryHorizonBounds.findPair_none_distinct
#print axioms Aleph.FiniteMemoryHorizonBounds.findPair_none_inj
#print axioms Aleph.FiniteMemoryHorizonBounds.findPair_some
#print axioms Aleph.FiniteMemoryHorizonBounds.first_bit_memory_fails_after_swap
#print axioms Aleph.FiniteMemoryHorizonBounds.gated_preserves
#print axioms Aleph.FiniteMemoryHorizonBounds.gated_run_preserves
#print axioms Aleph.FiniteMemoryHorizonBounds.head_bit_stable
#print axioms Aleph.FiniteMemoryHorizonBounds.identity_bits_one
#print axioms Aleph.FiniteMemoryHorizonBounds.identity_future_classes_two
#print axioms Aleph.FiniteMemoryHorizonBounds.index_shift
#print axioms Aleph.FiniteMemoryHorizonBounds.interleaved_lift_event_bound
#print axioms Aleph.FiniteMemoryHorizonBounds.iter_add
#print axioms Aleph.FiniteMemoryHorizonBounds.iter_closed
#print axioms Aleph.FiniteMemoryHorizonBounds.labelsAgree_compatible
#print axioms Aleph.FiniteMemoryHorizonBounds.lift_prefix_bound
#print axioms Aleph.FiniteMemoryHorizonBounds.no_total_budget_drop
#print axioms Aleph.FiniteMemoryHorizonBounds.no_total_refinement_drop
#print axioms Aleph.FiniteMemoryHorizonBounds.one_action_readout_agrees
#print axioms Aleph.FiniteMemoryHorizonBounds.one_le_two_pow
#print axioms Aleph.FiniteMemoryHorizonBounds.pair_memory_commutes
#print axioms Aleph.FiniteMemoryHorizonBounds.pair_memory_preserves_all_words
#print axioms Aleph.FiniteMemoryHorizonBounds.pair_sum_lt
#print axioms Aleph.FiniteMemoryHorizonBounds.perm_bits_two
#print axioms Aleph.FiniteMemoryHorizonBounds.perm_future_classes_four
#print axioms Aleph.FiniteMemoryHorizonBounds.perm_word_separates_zero_one
#print axioms Aleph.FiniteMemoryHorizonBounds.pigeon
#print axioms Aleph.FiniteMemoryHorizonBounds.refinement_prefix_bound
#print axioms Aleph.FiniteMemoryHorizonBounds.replicate_length
#print axioms Aleph.FiniteMemoryHorizonBounds.rowAgrees_iff
#print axioms Aleph.FiniteMemoryHorizonBounds.run_updates_commute
#print axioms Aleph.FiniteMemoryHorizonBounds.seventeen_into_sixteen
#print axioms Aleph.FiniteMemoryHorizonBounds.spending_prefix_invariant
#print axioms Aleph.FiniteMemoryHorizonBounds.squeeze_inj
#print axioms Aleph.FiniteMemoryHorizonBounds.squeeze_lt
#print axioms Aleph.FiniteMemoryHorizonBounds.stale_recall_refused
#print axioms Aleph.FiniteMemoryHorizonBounds.sumPow_eq
#print axioms Aleph.FiniteMemoryHorizonBounds.sumPow_succ
#print axioms Aleph.FiniteMemoryHorizonBounds.two_pow_succ_sum
#print axioms Aleph.FiniteMemoryHorizonBounds.unit_spending
#print axioms Aleph.FiniteMemoryHorizonBounds.unsafe_overwrite_is_blocked
