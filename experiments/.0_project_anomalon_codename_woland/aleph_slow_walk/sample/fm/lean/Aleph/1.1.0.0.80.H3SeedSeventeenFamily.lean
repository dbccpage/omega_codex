import Aleph.«1.1.0.0.132.Owe41Counterexample»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedSeventeenFamily.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Seventeenth through twenty-first: refutation, letter supply, named round, listing, refusal

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources (read-only pin):
* `lean4/Seventeenth/Answers.lean`, `lean4/Seventeenth/Rename.lean` (already the only fully
  carried Lean files; not rewritten here);
* `lean4/Eighteenth/Writing.lean` (`given_ne_bra`, `swapped_ne_given`, `swapped_ne_bra`);
* `code/eighteenth/writing.py` (`letter_supply`, `orbit_size`, `aut_size`);
* `paper/eighteenth/paper.md` (findings on writings, `P(L,n)/a`, sample 13800, named round);
* `code/twentieth/order.py` (a round is one change; inside-round order is not the closure);
* `lean4/Twentieth/Order.lean` (`addedCount`, `additions_diverge` stay in DER-95; not restated);
* `lean4/Twentyfirst/Refusal.lean` (five declarations on the base `Step`);
* `code/twentyfirst/refusal.py` (`refusal_result`, `explore_refusing`);
* `code/xry/changes.py`, `code/xry/state.py`, `code/xry/cost.py`.

Omega carrier: `WitnessedDifference.ObstructionReadings` (DER-95) and
`WitnessedDifference.Owe41Counterexample` (DER-503). Lists, not the pin's index mask.
`Reach17` is the base exploration on this carrier. No Mathlib.
Each proof is closed. No declared axiom.

Each public theorem carries one layer, named in its docstring.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedSeventeenFamily

open WitnessedDifference.ObstructionReadings
open WitnessedDifference.Owe41Counterexample

/-! ## Seventeenth: OWE-41 as worded is refuted -/

/-- Layer: structural obstruction.
Attainment of `costA t = n + 3` for every loop-free well-formed target with `a = 0` and
`b ∈ {0, 1}` is OWE-41. DER-503 refutes that statement. This does not prove OWE-41. -/
theorem seventeenth_attainment_as_worded_refuted :
    ¬ ∀ g : St, St.WF g → LoopFree g → g.a = 0 → (g.b = 0 ∨ g.b = 1) →
      ∃ n, Reach17 givenA g n ∧ n + 3 = costA g :=
  owe41_as_worded_false

/-! ## Eighteenth: three writings -/

/-- The beginning that asserts `b r a`, names left on `0` and `1`. -/
def braWritten : St := ⟨[0, 1], [(1, 0)], 0, 1⟩

/-- The given assertion with the two names exchanged. Terms stay `[0, 1]`. -/
def swappedGiven : St := ⟨[0, 1], [(1, 0)], 1, 0⟩

/-- Layer: formal distinction. -/
theorem given_ne_bra : givenA ≠ braWritten := by decide

/-- Layer: formal distinction. -/
theorem swapped_ne_given : swappedGiven ≠ givenA := by decide

/-- Layer: formal distinction. -/
theorem swapped_ne_bra : swappedGiven ≠ braWritten := by decide

/-! ## Letter supply `P(L, n) / aut` -/

/-- Falling factorial `L (L − 1) ⋯ (L − k + 1)`, and `0` once `k` exceeds `L`. -/
def falling (L k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k + 1 => if L < k + 1 then 0 else falling L k * (L - k)

/-- Writings of `n` terms from `letters` letters, quotient by a stabilizer of size `aut`. -/
def letterSupply (letters n aut : Nat) : Nat := falling letters n / aut

private theorem falling_succ_le {L k : Nat} (h : k + 1 ≤ L) :
    falling L (k + 1) = falling L k * (L - k) := by
  have hlt : ¬ L < k + 1 := Nat.not_lt.mpr h
  have e : falling L (k + 1) =
      (if L < k + 1 then 0 else falling L k * (L - k)) := rfl
  rw [e, if_neg hlt]

private theorem falling_next_mul (n L : Nat) : n ≤ L →
    falling (L + 1) n * (L + 1 - n) = (L + 1) * falling L n := by
  induction n with
  | zero =>
    intro _
    have e1 : falling (L + 1) 0 = 1 := rfl
    have e2 : falling L 0 = 1 := rfl
    rw [e1, e2]
    omega
  | succ n ih =>
    intro hn
    have hprev : n ≤ L := Nat.le_of_succ_le hn
    have hnext : n + 1 ≤ L + 1 := Nat.succ_le_succ hprev
    rw [falling_succ_le hnext, falling_succ_le hn]
    have e : (L + 1) - (n + 1) = L - n := by omega
    rw [e]
    have hmul := ih hprev
    calc
      falling (L + 1) n * ((L + 1) - n) * (L - n)
          = ((L + 1) * falling L n) * (L - n) := by rw [hmul]
      _ = (L + 1) * (falling L n * (L - n)) := by rw [Nat.mul_assoc]

private theorem mul_ne_zero_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Nat.pos_of_ne_zero (Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb))

private theorem falling_pos {L n : Nat} (h : n ≤ L) : 0 < falling L n := by
  induction n with
  | zero =>
    rw [show falling L 0 = 1 from rfl]
    exact Nat.succ_pos 0
  | succ n ih =>
    rw [falling_succ_le h]
    exact mul_ne_zero_pos (ih (Nat.le_of_succ_le h)) (by omega : 0 < L - n)

private theorem div_eq_witness {a b c : Nat} (ha : 0 < a) (h : b = a * c) : b / a = c := by
  rw [h]
  exact Nat.mul_div_cancel_left c ha

/-- Layer: operational specification.
With stabilizer `1`, the letter count is the falling factorial. -/
theorem letter_supply_one (letters n : Nat) : letterSupply letters n 1 = falling letters n := by
  unfold letterSupply
  exact Nat.div_one _

/-- Layer: operational specification.
Going from `L` letters to `L + 1` multiplies the count by `(L + 1) / (L + 1 − n)`,
once `aut` divides both falling factorials. -/
theorem letter_supply_ratio {L n aut : Nat} (hn : n ≤ L) (ha : 0 < aut)
    (hd1 : aut ∣ falling L n) (hd2 : aut ∣ falling (L + 1) n) :
    letterSupply (L + 1) n aut * (L + 1 - n) = (L + 1) * letterSupply L n aut := by
  obtain ⟨p0, hp0⟩ := hd1
  obtain ⟨q0, hq0⟩ := hd2
  have hp : p0 = letterSupply L n aut := by
    unfold letterSupply
    exact (div_eq_witness ha hp0).symm
  have hq : q0 = letterSupply (L + 1) n aut := by
    unfold letterSupply
    exact (div_eq_witness ha hq0).symm
  have hfallL : falling L n = aut * letterSupply L n aut := by rw [← hp, hp0]
  have hfallS : falling (L + 1) n = aut * letterSupply (L + 1) n aut := by rw [← hq, hq0]
  let k := L + 1 - n
  have hmul : aut * (letterSupply (L + 1) n aut * k) =
      aut * ((L + 1) * letterSupply L n aut) := by
    calc
      aut * (letterSupply (L + 1) n aut * k)
          = (aut * letterSupply (L + 1) n aut) * k := (Nat.mul_assoc _ _ _).symm
      _ = falling (L + 1) n * k := by rw [hfallS]
      _ = (L + 1) * falling L n := falling_next_mul n L hn
      _ = (L + 1) * (aut * letterSupply L n aut) := by rw [hfallL]
      _ = ((L + 1) * aut) * letterSupply L n aut := (Nat.mul_assoc _ _ _).symm
      _ = (aut * (L + 1)) * letterSupply L n aut := by rw [Nat.mul_comm (L + 1) aut]
      _ = aut * ((L + 1) * letterSupply L n aut) := Nat.mul_assoc _ _ _
  exact Nat.eq_of_mul_eq_mul_left ha hmul

private theorem pos_of_mul_pos_left {a b : Nat} (h : 0 < a * b) : 0 < b := by
  cases b with
  | zero =>
    rw [Nat.mul_zero] at h
    exact absurd h (Nat.lt_irrefl 0)
  | succ _ =>
    exact Nat.succ_pos _

private theorem lt_of_mul_lt_mul_right {a b c : Nat} (h : b * a < c * a) : b < c := by
  induction c generalizing b with
  | zero =>
    rw [Nat.zero_mul] at h
    exact absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    cases b with
    | zero => exact Nat.succ_pos _
    | succ b =>
      have h' : b * a < c * a := by
        rw [Nat.succ_mul, Nat.succ_mul] at h
        exact Nat.lt_of_add_lt_add_right h
      exact Nat.succ_lt_succ (ih h')

/-- Layer: operational specification.
Under the same divisibility, one more letter strictly raises the count when `n ≥ 1`. -/
theorem letter_supply_grows {L n aut : Nat} (hn : 1 ≤ n) (ha : 0 < aut) (hL : n ≤ L)
    (hd1 : aut ∣ falling L n) (hd2 : aut ∣ falling (L + 1) n) :
    letterSupply L n aut < letterSupply (L + 1) n aut := by
  have hr := letter_supply_ratio hL ha hd1 hd2
  let k := L + 1 - n
  have hk : k < L + 1 := by omega
  have hp0 : 0 < letterSupply L n aut := by
    obtain ⟨p0, hp⟩ := hd1
    have heq : p0 = letterSupply L n aut := by
      unfold letterSupply
      exact (div_eq_witness ha hp).symm
    have hfall : falling L n = aut * letterSupply L n aut := by
      rw [← heq]
      exact hp
    have hmul : 0 < aut * letterSupply L n aut := by
      rw [← hfall]
      exact falling_pos hL
    exact pos_of_mul_pos_left hmul
  have hlt : letterSupply L n aut * k < letterSupply L n aut * (L + 1) :=
    Nat.mul_lt_mul_of_pos_left hk hp0
  have hcomm : letterSupply L n aut * (L + 1) = letterSupply (L + 1) n aut * k := by
    rw [Nat.mul_comm (letterSupply L n aut) (L + 1)]
    exact hr.symm
  rw [hcomm] at hlt
  exact lt_of_mul_lt_mul_right hlt

/-- Layer: operational specification.
Stabilizer `1` needs no extra divisibility: no finite letter supply bounds the count. -/
theorem no_finite_supply_bounds_stabilizer_one {L n : Nat} (hn : 1 ≤ n) (hL : n ≤ L) :
    letterSupply L n 1 < letterSupply (L + 1) n 1 := by
  have hd1 : (1 : Nat) ∣ falling L n := ⟨falling L n, (Nat.one_mul _).symm⟩
  have hd2 : (1 : Nat) ∣ falling (L + 1) n := ⟨falling (L + 1) n, (Nat.one_mul _).symm⟩
  exact letter_supply_grows hn (Nat.succ_pos 0) hL hd1 hd2

/-- Layer: operational specification.
Pin sample: three terms, stabilizer one, twenty-five letters, thirteen thousand eight hundred. -/
theorem sample_letters_25 : letterSupply 25 3 1 = 13800 := by decide

/-! ## Named round -/

/-- The pin's fewest-changes count from `givenA`: `costA t − costA givenA`, and that cost is `3`. -/
def baseCountA (t : St) : Nat := costA t - 3

/-!
Lower bound.
Task: reach `t` from `givenA`.
Comparison class: finite `Reach17` sequences. Each change is one named round.
Cost measure: the number of changes `n`, set against `baseCountA t = costA t - 3`.
-/

/-- Layer: operational specification. -/
theorem named_round_at_least_base_count {t : St} {n : Nat} (h : Reach17 givenA t n) :
    baseCountA t ≤ n := by
  have hb := cost_lower_bound_A h
  unfold baseCountA
  omega

/-- Layer: operational specification.
A round that meets the cost bound equals the base count, and no shorter `Reach17` round
reaches that target. Equality for every OWE-41 target is
`seventeenth_attainment_as_worded_refuted`. -/
theorem named_round_eq_base_count_of_attaining {t : St} {n : Nat}
    (_h : Reach17 givenA t n) (hc : costA t = n + 3) :
    baseCountA t = n ∧ ∀ m, Reach17 givenA t m → n ≤ m := by
  refine ⟨?_, ?_⟩
  · unfold baseCountA
    omega
  · intro m hm
    have := cost_lower_bound_A hm
    omega

/-- Layer: operational specification.
The bound is attained at `cleared` (round 1) and at `oneTerm` (round 2). -/
theorem named_round_attained_at_two_targets :
    baseCountA cleared = 1 ∧ Reach17 givenA cleared 1 ∧
      baseCountA oneTerm = 2 ∧ Reach17 givenA oneTerm 2 := by
  have h := cost_bound_attained
  exact ⟨rfl, h.1, rfl, h.2.2.1⟩

/-! ## Orbit times stabilizer -/

private theorem not_of_decide_false {p : Prop} [Decidable p] (h : decide p = false) : ¬ p := by
  intro hp
  rw [decide_eq_true hp] at h
  exact Bool.noConfusion h

private theorem decide_eq_false_of_not {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := by
  match hdec : decide p with
  | true => exact absurd (of_decide_eq_true hdec) h
  | false => rfl

/-- A finite group acting on a carrier. -/
structure GroupAct (G S : Type) where
  elems : List G
  nodup : elems.Nodup
  mul : G → G → G
  one : G
  inv : G → G
  one_mem : one ∈ elems
  mul_mem : (g h : G) → g ∈ elems → h ∈ elems → mul g h ∈ elems
  inv_mem : (g : G) → g ∈ elems → inv g ∈ elems
  mul_assoc : (g h k : G) → g ∈ elems → h ∈ elems → k ∈ elems →
    mul (mul g h) k = mul g (mul h k)
  one_mul : (g : G) → g ∈ elems → mul one g = g
  mul_one : (g : G) → g ∈ elems → mul g one = g
  inv_mul : (g : G) → g ∈ elems → mul (inv g) g = one
  mul_inv : (g : G) → g ∈ elems → mul g (inv g) = one
  act : G → S → S
  act_one : (s : S) → act one s = s
  act_mul : (g h : G) → (s : S) → g ∈ elems → h ∈ elems →
    act (mul g h) s = act g (act h s)

private def erase1 {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: l => if a = b then l else b :: erase1 a l

private theorem mem_erase1_of_ne {α : Type} [DecidableEq α] {a b : α} {l : List α}
    (hne : b ≠ a) (hb : b ∈ l) : b ∈ erase1 a l := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    rw [erase1]
    by_cases h : a = c
    · rw [if_pos h]
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd h.symm hne
      · exact hb
    · rw [if_neg h]
      rcases List.mem_cons.1 hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hb)

private theorem mem_of_mem_erase1 {α : Type} [DecidableEq α] {a b : α} {l : List α}
    (hb : b ∈ erase1 a l) : b ∈ l := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    rw [erase1] at hb
    by_cases h : a = c
    · rw [if_pos h] at hb
      exact List.mem_cons_of_mem _ hb
    · rw [if_neg h] at hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hb)

private theorem not_mem_erase1_self {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hl : l.Nodup) (ha : a ∈ l) : a ∉ erase1 a l := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := List.nodup_cons.1 hl
    rw [erase1]
    by_cases h : a = c
    · rw [if_pos h]
      intro ha'
      exact hc (h ▸ ha')
    · rw [if_neg h]
      intro hm
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h rfl
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact h rfl
        · exact ih hl ha hm

private theorem length_erase1_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : (erase1 a l).length + 1 = l.length := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons c l ih =>
    rw [erase1]
    by_cases h : a = c
    · rw [if_pos h]
      rfl
    · rw [if_neg h]
      rcases List.mem_cons.1 ha with rfl | ha
      · exact absurd rfl (Ne.symm h)
      · have ihv := ih ha
        have hcons : (c :: erase1 a l).length = (erase1 a l).length + 1 := rfl
        have htail : (c :: l).length = l.length + 1 := rfl
        omega

private theorem nodup_erase1 {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hl : l.Nodup) : (erase1 a l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := List.nodup_cons.1 hl
    rw [erase1]
    by_cases h : a = c
    · rw [if_pos h]
      exact hl
    · rw [if_neg h]
      exact List.nodup_cons.2 ⟨fun hm => hc (mem_of_mem_erase1 hm), ih hl⟩

private theorem length_eq_of_mutual {α : Type} [DecidableEq α] (a b : List α)
    (ha : a.Nodup) (hb : b.Nodup) (hab : ∀ x, x ∈ a → x ∈ b)
    (hba : ∀ x, x ∈ b → x ∈ a) : a.length = b.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y _ => exact absurd (hba y List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    have hx : x ∈ b := hab x List.mem_cons_self
    have hxs : xs.Nodup := (List.nodup_cons.1 ha).2
    have hxn : x ∉ xs := (List.nodup_cons.1 ha).1
    have hb' : (erase1 x b).Nodup := nodup_erase1 hb
    have hab' : ∀ y, y ∈ xs → y ∈ erase1 x b := by
      intro y hy
      have hyb : y ∈ b := hab y (List.mem_cons_of_mem _ hy)
      have hne : y ≠ x := fun e => hxn (e ▸ hy)
      exact mem_erase1_of_ne hne hyb
    have hba' : ∀ y, y ∈ erase1 x b → y ∈ xs := by
      intro y hy
      have hyb : y ∈ b := mem_of_mem_erase1 hy
      have hne : y ≠ x := fun e => not_mem_erase1_self hb hx (e ▸ hy)
      rcases List.mem_cons.1 (hba y hyb) with rfl | h
      · exact absurd rfl hne
      · exact h
    have ihv := ih (erase1 x b) hxs hb' hab' hba'
    have hlen : b.length = (erase1 x b).length + 1 := (length_erase1_of_mem hx).symm
    have hcons : (x :: xs).length = xs.length + 1 := rfl
    omega

private def oneCopy {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ oneCopy l then oneCopy l else a :: oneCopy l

private theorem mem_oneCopy {α : Type} [DecidableEq α] {a : α} {l : List α} :
    a ∈ oneCopy l ↔ a ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons b l ih =>
    have e : oneCopy (b :: l) = if b ∈ oneCopy l then oneCopy l else b :: oneCopy l := rfl
    rw [e]
    by_cases hb : b ∈ oneCopy l
    · rw [if_pos hb, List.mem_cons, ih]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact ih.1 hb
        · exact h
    · rw [if_neg hb, List.mem_cons, List.mem_cons, ih]

private theorem oneCopy_nodup {α : Type} [DecidableEq α] (l : List α) : (oneCopy l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    have e : oneCopy (b :: l) = if b ∈ oneCopy l then oneCopy l else b :: oneCopy l := rfl
    rw [e]
    by_cases hb : b ∈ oneCopy l
    · rw [if_pos hb]
      exact ih
    · rw [if_neg hb]
      exact List.nodup_cons.2 ⟨hb, ih⟩

private theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 h
    rw [List.filter_cons]
    by_cases hc : p x = true
    · rw [if_pos hc]
      exact List.nodup_cons.2 ⟨fun hm => hx (List.mem_filter.1 hm).1, ih hl⟩
    · rw [if_neg hc]
      exact ih hl

private theorem nodup_map_injOn {α β : Type} [DecidableEq β] {f : α → β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hl
    have hmap : (x :: l).map f = f x :: l.map f := rfl
    rw [hmap]
    refine List.nodup_cons.2 ⟨?_, ih hl (fun a b ha hb he =>
      hf a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) he)⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    exact hx (hf x y List.mem_cons_self (List.mem_cons_of_mem _ hy) he.symm ▸ hy)

private theorem length_filter_split {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => decide (p a = false))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hpa : p a = true
    · rw [if_pos hpa]
      have hnot : ¬ decide (p a = false) = true := by
        intro ht
        exact Bool.noConfusion (hpa.symm.trans (of_decide_eq_true ht))
      rw [if_neg hnot]
      have h1 : (a :: l.filter p).length = (l.filter p).length + 1 := rfl
      have h2 : (a :: l).length = l.length + 1 := rfl
      omega
    · have hpf : p a = false := by
        cases h : p a
        · rfl
        · exact absurd h hpa
      have hneg : ¬ p a = true := fun h => Bool.noConfusion (hpf.symm.trans h)
      rw [if_neg hneg]
      have ht : decide (p a = false) = true := decide_eq_true hpf
      rw [if_pos ht]
      have h1 : (a :: l.filter (fun b => decide (p b = false))).length =
          (l.filter (fun b => decide (p b = false))).length + 1 := rfl
      have h2 : (a :: l).length = l.length + 1 := rfl
      omega

private theorem left_inj {G S : Type} (A : GroupAct G S) {h g1 g2 : G}
    (hh : h ∈ A.elems) (hg1 : g1 ∈ A.elems) (hg2 : g2 ∈ A.elems)
    (he : A.mul h g1 = A.mul h g2) : g1 = g2 := by
  have h1 : A.mul (A.inv h) (A.mul h g1) = A.mul (A.inv h) (A.mul h g2) :=
    congrArg (fun g => A.mul (A.inv h) g) he
  have hinv : A.inv h ∈ A.elems := A.inv_mem h hh
  rw [← A.mul_assoc (A.inv h) h g1 hinv hh hg1, ← A.mul_assoc (A.inv h) h g2 hinv hh hg2,
    A.inv_mul h hh, A.one_mul g1 hg1, A.one_mul g2 hg2] at h1
  exact h1

/-- Distinct images of `s`. -/
def orbitOf {G S : Type} [DecidableEq S] (A : GroupAct G S) (s : S) : List S :=
  oneCopy (A.elems.map (fun g => A.act g s))

/-- Group elements that fix `s`. -/
def stabOf {G S : Type} [DecidableEq S] (A : GroupAct G S) (s : S) : List G :=
  A.elems.filter (fun g => decide (A.act g s = s))

private def fiberOf {G S : Type} [DecidableEq S] (A : GroupAct G S) (s t : S) : List G :=
  A.elems.filter (fun g => decide (A.act g s = t))

private theorem fiber_length_eq_stab {G S : Type} [DecidableEq G] [DecidableEq S]
    (A : GroupAct G S) (s t : S) (h : G) (hh : h ∈ A.elems) (ht : A.act h s = t) :
    (fiberOf A s t).length = (stabOf A s).length := by
  let f : G → G := fun k => A.mul h k
  have hstab_nodup : (stabOf A s).Nodup := nodup_filter _ A.nodup
  have hf_nodup : ((stabOf A s).map f).Nodup := by
    refine nodup_map_injOn hstab_nodup ?_
    intro a b ha hb he
    have ha' : a ∈ A.elems := (List.mem_filter.1 ha).1
    have hb' : b ∈ A.elems := (List.mem_filter.1 hb).1
    exact left_inj A hh ha' hb' he
  have hsame : ∀ g, g ∈ (stabOf A s).map f ↔ g ∈ fiberOf A s t := by
    intro g
    constructor
    · intro hg
      obtain ⟨k, hk, he⟩ := List.mem_map.1 hg
      have hk' : k ∈ A.elems := (List.mem_filter.1 hk).1
      have hfix : A.act k s = s := of_decide_eq_true (List.mem_filter.1 hk).2
      have hgmem : g ∈ A.elems := he ▸ A.mul_mem h k hh hk'
      have hact : A.act g s = t := by
        rw [← he, A.act_mul h k s hh hk', hfix, ht]
      exact List.mem_filter.2 ⟨hgmem, decide_eq_true hact⟩
    · intro hg
      obtain ⟨hgmem, hactd⟩ := List.mem_filter.1 hg
      have hact : A.act g s = t := of_decide_eq_true hactd
      have hkinv : A.inv h ∈ A.elems := A.inv_mem h hh
      let k := A.mul (A.inv h) g
      have hkmem : k ∈ A.elems := A.mul_mem (A.inv h) g hkinv hgmem
      have hkfix : A.act k s = s := by
        rw [A.act_mul (A.inv h) g s hkinv hgmem, hact, ← ht]
        rw [(A.act_mul (A.inv h) h s hkinv hh).symm, A.inv_mul h hh, A.act_one s]
      have hkstab : k ∈ stabOf A s := List.mem_filter.2 ⟨hkmem, decide_eq_true hkfix⟩
      have heq : f k = g := by
        show A.mul h (A.mul (A.inv h) g) = g
        rw [← A.mul_assoc h (A.inv h) g hh hkinv hgmem, A.mul_inv h hh, A.one_mul g hgmem]
      exact List.mem_map.2 ⟨k, hkstab, heq⟩
  have hlen := length_eq_of_mutual ((stabOf A s).map f) (fiberOf A s t) hf_nodup
    (nodup_filter _ A.nodup) (fun g hg => (hsame g).1 hg) (fun g hg => (hsame g).2 hg)
  rw [List.length_map] at hlen
  exact hlen.symm

private theorem length_by_fibers {G S : Type} [DecidableEq G] [DecidableEq S]
    (act : G → S) (l : List G) (keys : List S) (k : Nat)
    (hl : l.Nodup) (hk : keys.Nodup)
    (hcover : ∀ g, g ∈ l → act g ∈ keys)
    (hfiber : ∀ t, t ∈ keys → (l.filter (fun g => decide (act g = t))).length = k) :
    l.length = keys.length * k := by
  induction keys generalizing l with
  | nil =>
    cases l with
    | nil =>
      exact (Nat.zero_mul k).symm
    | cons g _ =>
      exact absurd (hcover g List.mem_cons_self) List.not_mem_nil
  | cons t keys ih =>
    obtain ⟨htkeys, hktail⟩ := List.nodup_cons.1 hk
    let p : G → Bool := fun g => decide (act g = t)
    have hsplit := length_filter_split p l
    let rest := l.filter (fun g => decide (p g = false))
    have hrest_nodup : rest.Nodup := nodup_filter _ hl
    have hcover' : ∀ g, g ∈ rest → act g ∈ keys := by
      intro g hg
      have hgl : g ∈ l := (List.mem_filter.1 hg).1
      have hne : act g ≠ t := not_of_decide_false
        (of_decide_eq_true (List.mem_filter.1 hg).2)
      rcases List.mem_cons.1 (hcover g hgl) with heq | hk'
      · exact absurd heq hne
      · exact hk'
    have hfiber' : ∀ t', t' ∈ keys →
        (rest.filter (fun g => decide (act g = t'))).length = k := by
      intro t' ht'
      have hne : t' ≠ t := fun e => htkeys (e ▸ ht')
      have hsame : ∀ g, g ∈ rest.filter (fun g => decide (act g = t')) ↔
          g ∈ l.filter (fun g => decide (act g = t')) := by
        intro g
        constructor
        · intro hg
          obtain ⟨hgrest, heq⟩ := List.mem_filter.1 hg
          exact List.mem_filter.2 ⟨(List.mem_filter.1 hgrest).1, heq⟩
        · intro hg
          obtain ⟨hgl, heq⟩ := List.mem_filter.1 hg
          have hact : act g = t' := of_decide_eq_true heq
          have hpf : p g = false := decide_eq_false_of_not (fun ht => hne (hact.symm.trans ht))
          have hrest : g ∈ rest := List.mem_filter.2 ⟨hgl, decide_eq_true hpf⟩
          exact List.mem_filter.2 ⟨hrest, heq⟩
      have hlen := length_eq_of_mutual
        (rest.filter (fun g => decide (act g = t')))
        (l.filter (fun g => decide (act g = t')))
        (nodup_filter _ hrest_nodup) (nodup_filter _ hl)
        (fun g hg => (hsame g).1 hg) (fun g hg => (hsame g).2 hg)
      rw [hlen]
      exact hfiber t' (List.mem_cons_of_mem _ ht')
    have hrest_len : rest.length = keys.length * k :=
      ih rest hrest_nodup hktail hcover' hfiber'
    have hf : (l.filter p).length = k := hfiber t List.mem_cons_self
    have hkeys : (t :: keys).length = keys.length + 1 := rfl
    calc
      l.length = (l.filter p).length + rest.length := hsplit.symm
      _ = k + keys.length * k := by rw [hf, hrest_len]
      _ = (keys.length + 1) * k := by rw [Nat.add_comm, Nat.add_mul, Nat.one_mul]
      _ = (t :: keys).length * k := by rw [hkeys]

/-- Layer: operational specification.
For a finite group action, the number of images times the number of elements that fix
`s` is the number of group elements. -/
theorem orbit_mul_stabilizer {G S : Type} [DecidableEq G] [DecidableEq S]
    (A : GroupAct G S) (s : S) :
    (orbitOf A s).length * (stabOf A s).length = A.elems.length := by
  have hcover : ∀ g, g ∈ A.elems → A.act g s ∈ orbitOf A s := by
    intro g hg
    exact mem_oneCopy.2 (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hfiber : ∀ t, t ∈ orbitOf A s → (fiberOf A s t).length = (stabOf A s).length := by
    intro t ht
    obtain ⟨h, hh, he⟩ := List.mem_map.1 (mem_oneCopy.1 ht)
    exact fiber_length_eq_stab A s t h hh he
  have hlen := length_by_fibers (fun g => A.act g s) A.elems (orbitOf A s)
    (stabOf A s).length A.nodup (oneCopy_nodup _) hcover hfiber
  exact hlen.symm

/-- The group of order two: identity and the swap of `0` with `1`. -/
inductive S2 where
  | id
  | swap
  deriving DecidableEq, Repr

def mulS2 : S2 → S2 → S2
  | .id, g => g
  | g, .id => g
  | .swap, .swap => .id

def invS2 (g : S2) : S2 := g

/-- Swap `0` and `1`. Every other index stays. -/
def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

private theorem swap01_invol : ∀ n, swap01 (swap01 n) = n
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

private theorem map_id_list (l : List Nat) : l.map (fun n => n) = l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    have e : (n :: l).map (fun m => m) = n :: l.map (fun m => m) := rfl
    rw [e, ih]

private theorem map_id_pairs (l : List (Nat × Nat)) :
    l.map (renamePair (fun n => n)) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : (p :: l).map (renamePair (fun n => n)) =
        renamePair (fun n => n) p :: l.map (renamePair (fun n => n)) := rfl
    rw [e, ih]
    have : renamePair (fun n => n) p = p := Prod.ext rfl rfl
    rw [this]

private theorem rename_pointwise {π ρ : Nat → Nat} (h : ∀ n, π n = ρ n) (s : St) :
    rename π s = rename ρ s := by
  cases s with
  | mk T A a b =>
    have hT : T.map π = T.map ρ := List.map_congr_left (fun n _ => h n)
    have hA : A.map (renamePair π) = A.map (renamePair ρ) :=
      List.map_congr_left (fun p _ => Prod.ext (h p.1) (h p.2))
    show (⟨T.map π, A.map (renamePair π), π a, π b⟩ : St) =
      ⟨T.map ρ, A.map (renamePair ρ), ρ a, ρ b⟩
    rw [hT, hA, h a, h b]

private theorem rename_id (s : St) : rename (fun n => n) s = s := by
  cases s with
  | mk T A a b =>
    show (⟨T.map (fun n => n), A.map (renamePair (fun n => n)), a, b⟩ : St) = ⟨T, A, a, b⟩
    rw [map_id_list T, map_id_pairs A]

private theorem rename_comp (π ρ : Nat → Nat) (s : St) :
    rename π (rename ρ s) = rename (fun n => π (ρ n)) s := by
  cases s with
  | mk T A a b =>
    have hT : (T.map ρ).map π = T.map (fun n => π (ρ n)) := by
      rw [List.map_map]
      rfl
    have hA : (A.map (renamePair ρ)).map (renamePair π) =
        A.map (renamePair (fun n => π (ρ n))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      rfl
    show rename π (rename ρ ⟨T, A, a, b⟩) = rename (fun n => π (ρ n)) ⟨T, A, a, b⟩
    rw [show rename ρ (⟨T, A, a, b⟩ : St) =
      ⟨T.map ρ, A.map (renamePair ρ), ρ a, ρ b⟩ from rfl]
    rw [show rename π (⟨T.map ρ, A.map (renamePair ρ), ρ a, ρ b⟩ : St) =
      ⟨(T.map ρ).map π, (A.map (renamePair ρ)).map (renamePair π), π (ρ a), π (ρ b)⟩ from rfl]
    rw [show rename (fun n => π (ρ n)) (⟨T, A, a, b⟩ : St) =
      ⟨T.map (fun n => π (ρ n)), A.map (renamePair (fun n => π (ρ n))),
        π (ρ a), π (ρ b)⟩ from rfl]
    rw [hT, hA]

private theorem rename_swap_invol (s : St) : rename swap01 (rename swap01 s) = s := by
  rw [rename_comp]
  have h := rename_pointwise swap01_invol s
  rw [h]
  exact rename_id s

def actS2 : S2 → St → St
  | .id, s => s
  | .swap, s => rename swap01 s

private theorem actS2_mul (g h : S2) (s : St) :
    actS2 (mulS2 g h) s = actS2 g (actS2 h s) := by
  cases g <;> cases h
  · rfl
  · rfl
  · rfl
  · exact (rename_swap_invol s).symm

def s2Elems : List S2 := [S2.id, S2.swap]

def s2Act : GroupAct S2 St where
  elems := s2Elems
  nodup := by decide
  mul := mulS2
  one := S2.id
  inv := invS2
  one_mem := by decide
  mul_mem := by
    intro g h _ _
    cases g <;> cases h <;> decide
  inv_mem := by
    intro g _
    cases g <;> decide
  mul_assoc := by
    intro g h k _ _ _
    cases g <;> cases h <;> cases k <;> rfl
  one_mul := by
    intro g _
    cases g <;> rfl
  mul_one := by
    intro g _
    cases g <;> rfl
  inv_mul := by
    intro g _
    cases g <;> rfl
  mul_inv := by
    intro g _
    cases g <;> rfl
  act := actS2
  act_one := fun _ => rfl
  act_mul := by
    intro g h s _ _
    exact actS2_mul g h s

/-- `0! = 1`, `(n + 1)! = (n + 1) · n!`. Local, not `Nat.factorial`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Layer: operational specification.
What is given, acted on by swapping its two terms: two writings, one fixer, product `2!`. -/
theorem given_orbit_mul_stab_fact_two :
    (orbitOf s2Act givenA).length * (stabOf s2Act givenA).length = fact 2 := by
  rw [orbit_mul_stabilizer s2Act givenA]
  show s2Elems.length = fact 2
  decide

/-! ## Twentieth: the least round does not depend on the listing -/

/-- A finite family of unobstructed attempts. Not the signed size difference `addedCount`. -/
structure AttemptFamily where
  attempts : St → List St
  sound : ∀ s t : St, t ∈ attempts s → ∃ st : Step17 s t, st.Unobstructed

/-- One listing of an attempt family. Two listings have the same members at each state. -/
structure ListingOf (F : AttemptFamily) where
  targets : St → List St
  same : ∀ s t : St, t ∈ targets s ↔ t ∈ F.attempts s

def expand {F : AttemptFamily} (L : ListingOf F) : List St → List St
  | [] => []
  | s :: wave => L.targets s ++ expand L wave

private theorem mem_expand {F : AttemptFamily} (L : ListingOf F) (t : St) (wave : List St) :
    t ∈ expand L wave ↔ ∃ s, s ∈ wave ∧ t ∈ F.attempts s := by
  induction wave with
  | nil =>
    constructor
    · intro h
      exact absurd h List.not_mem_nil
    · intro h
      obtain ⟨_, hs, _⟩ := h
      exact absurd hs List.not_mem_nil
  | cons s wave ih =>
    rw [expand, List.mem_append]
    constructor
    · rintro (h | h)
      · exact ⟨s, List.mem_cons_self, (L.same s t).1 h⟩
      · obtain ⟨s', hs, ht⟩ := ih.1 h
        exact ⟨s', List.mem_cons_of_mem _ hs, ht⟩
    · rintro ⟨s', hs, ht⟩
      rcases List.mem_cons.1 hs with heq | hrest
      · exact Or.inl ((L.same s t).2 (heq ▸ ht))
      · exact Or.inr (ih.2 ⟨s', hrest, ht⟩)

/-- Rounds of one change: round `0` is the start, and each later round expands the previous wave. -/
def waves {F : AttemptFamily} (L : ListingOf F) (s : St) : Nat → List St
  | 0 => [s]
  | n + 1 => expand L (waves L s n)

/-- Reached by `n` attempts from the family, whatever listing is used to enumerate them. -/
inductive ReachAlong (F : AttemptFamily) (s : St) : St → Nat → Prop
  | refl : ReachAlong F s s 0
  | step (t : St) {u : St} {n : Nat} : ReachAlong F s t n → u ∈ F.attempts t →
      ReachAlong F s u (n + 1)

/-- Layer: operational specification.
A family-step is an unobstructed `Step17`, so a family sequence is a `Reach17` sequence. -/
theorem reachAlong_imp_reach17 {F : AttemptFamily} {s t : St} {n : Nat}
    (h : ReachAlong F s t n) : Reach17 s t n := by
  induction h with
  | refl => exact Reach17.refl
  | step _ hprev hmem ih =>
    obtain ⟨st, hu⟩ := F.sound _ _ hmem
    exact Reach17.step ih st hu

/-- Layer: operational specification.
Membership at round `n` is reachability along the family, so it does not read the listing. -/
theorem mem_waves_iff_reachAlong {F : AttemptFamily} (L : ListingOf F) (s : St) :
    ∀ n t, t ∈ waves L s n ↔ ReachAlong F s t n := by
  intro n
  induction n with
  | zero =>
    intro t
    constructor
    · intro h
      rcases List.mem_cons.1 h with rfl | hnil
      · exact ReachAlong.refl
      · exact absurd hnil List.not_mem_nil
    · intro h
      cases h
      exact List.mem_cons_self
  | succ n ih =>
    intro t
    constructor
    · intro h
      obtain ⟨prev, hprev, ht⟩ := (mem_expand L t (waves L s n)).1 h
      exact ReachAlong.step prev ((ih prev).1 hprev) ht
    · intro h
      cases h with
      | step prev hprev hmem =>
        exact (mem_expand L t (waves L s n)).2 ⟨prev, (ih prev).2 hprev, hmem⟩

/-!
Minimum.
Task: the first round in which `t` is reached from `s` along one finite attempt family.
Comparison class: two listings of that family. A round is one `expand` of the whole
previous wave, so every attempt on every state of that wave is taken before the next round.
Cost measure: the number of rounds.
This is not `addedCount` and not `additions_diverge`.
-/

/-- Layer: operational specification. -/
theorem least_round_independent_of_listing {F : AttemptFamily}
    (L₁ L₂ : ListingOf F) {s t : St} {n : Nat}
    (h : t ∈ waves L₁ s n) (hm : ∀ m, m < n → t ∉ waves L₁ s m) :
    t ∈ waves L₂ s n ∧ ∀ m, m < n → t ∉ waves L₂ s m := by
  refine ⟨(mem_waves_iff_reachAlong L₂ s n t).2
      ((mem_waves_iff_reachAlong L₁ s n t).1 h), ?_⟩
  intro m hlt hin
  exact hm m hlt ((mem_waves_iff_reachAlong L₁ s m t).2
    ((mem_waves_iff_reachAlong L₂ s m t).1 hin))

/-! ## Twenty-first: refusal on the base exploration -/

/-- An unobstructed `Step17`. On this carrier that is the base step. -/
def BaseStep (s t : St) : Prop := ∃ st : Step17 s t, st.Unobstructed

/-- A change whose outcome asserts no `x r x`. -/
def RefusingStep (s t : St) : Prop := ∃ _st : Step17 s t, ¬ HasXrx t

/-- A refused change is recorded and changes nothing. -/
def refusalResult (s : St) : St := s

/-- Layer: operational specification. -/
theorem refusal_changes_nothing (s : St) : refusalResult s = s := rfl

/-- Layer: operational specification.
On a loop-free source, refusing the outcome and refusing the local cause are the same step. -/
theorem baseStep_iff_refusing_of_loopFree {s t : St} (hs : LoopFree s) :
    BaseStep s t ↔ RefusingStep s t := by
  constructor
  · rintro ⟨st, hu⟩
    exact ⟨st, fun hx => hu ((m1_iff_m2_of_loopFree st hs).2 hx)⟩
  · rintro ⟨st, hn⟩
    exact ⟨st, fun hm => hn (m1_imp_m2 st hm)⟩

/-- Layer: operational specification.
No base step runs from a loop-free state to a state that is not loop-free.
Pin `no_step_to_illegal`, read on `BaseStep` and `LoopFree`. -/
theorem no_step_to_illegal {s t : St} (hs : LoopFree s) (ht : ¬ LoopFree t) :
    ¬ BaseStep s t := by
  intro h
  obtain ⟨st, hu⟩ := h
  exact ht (st.loopFree_out hs hu)

/-- Layer: operational specification. Identifying `a` with `b` in `givenA` is not loop-free. -/
theorem identify_given_illegal : ¬ LoopFree (givenA.identify 0 1) := by decide

/-- Layer: operational specification. That identification is not a base step. -/
theorem identify_given_refused : ¬ BaseStep givenA (givenA.identify 0 1) :=
  no_step_to_illegal given_fixture.1 identify_given_illegal

/-- Layer: operational specification. Adding the fresh term `2` is a base step. -/
theorem refusal_continues_by_a_term : BaseStep givenA (givenA.addTerm 2) := by
  refine ⟨Step17.addTerm 2 ?_, ?_⟩
  · decide
  · intro h
    exact h

/-- Layer: operational specification. Removing `a r b` is a base step. -/
theorem refusal_continues_by_removal : BaseStep givenA cleared :=
  ⟨removeArb, fun h => h⟩

/-- Refusing sequences: every step's outcome asserts no `x r x`. -/
inductive ReachRefusing (s : St) : St → Nat → Prop
  | refl : ReachRefusing s s 0
  | step {t u : St} {n : Nat} : ReachRefusing s t n → RefusingStep t u →
      ReachRefusing s u (n + 1)

/-- Layer: operational specification.
From a loop-free start, the refusing closure and `Reach17` are the same states at the
same round counts. This is the list carrier. It does not state the pin's canonical-index
census totals. -/
theorem reachRefusing_iff_reach17 {s t : St} {n : Nat} (hs : LoopFree s) :
    ReachRefusing s t n ↔ Reach17 s t n := by
  constructor
  · intro h
    induction h with
    | refl => exact Reach17.refl
    | step _ rst ih =>
      obtain ⟨st, hn⟩ := rst
      exact Reach17.step ih st (fun hm => hn (m1_imp_m2 st hm))
  · intro h
    induction h with
    | refl => exact ReachRefusing.refl
    | step hprev st hu ih =>
      have hsrc := hprev.loopFree hs
      exact ReachRefusing.step ih ⟨st, fun hx => hu ((m1_iff_m2_of_loopFree st hsrc).2 hx)⟩

end WitnessedDifference.H3SeedSeventeenFamily
