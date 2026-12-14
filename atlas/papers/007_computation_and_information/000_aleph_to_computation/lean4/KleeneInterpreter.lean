import Computation.KleeneArithmetic

namespace ComputationReview.KleeneInterpreter

open OmegaCodex.Computation.KleeneDeciders
open OmegaCodex.Computation.KleeneArithmetic

/-- Fuel bounds the height of an evaluation tree. Each premise of a constructor gets the predecessor budget. -/
def run : Nat → Code → Nat → Option Nat
  | 0, _, _ => none
  | k+1, c, x =>
    match c with
    | .zero => some 0
    | .succ => some (x+1)
    | .left => some (unpair x).1
    | .right => some (unpair x).2
    | .pair a b => do
      let y ← run k a x
      let z ← run k b x
      return pair y z
    | .comp a b => do
      let y ← run k b x
      run k a y
    | .prec a b =>
      let (p,n) := unpair x
      match n with
      | 0 => run k a p
      | n+1 => do
        let old ← run k (.prec a b) (pair p n)
        run k b (pair p (pair n old))
    | .search body =>
      let (p,n) := unpair x
      do
        let v ← run k body x
        if v = 0 then return n else run k (.search body) (pair p (n+1))

theorem run_sound (k : Nat) {c : Code} {x v : Nat} (hit : run k c x = some v) : Eval c x v := by
  induction k generalizing c x v with
  | zero => simp [run] at hit
  | succ k ih =>
    cases c with
    | zero => simp [run] at hit; subst v; exact .zero _
    | succ => simp [run] at hit; subst v; exact .succ _
    | left => simp [run] at hit; subst v; have h := Eval.left (unpair x).1 (unpair x).2; rwa [pair_unpair] at h
    | right => simp [run] at hit; subst v; have h := Eval.right (unpair x).1 (unpair x).2; rwa [pair_unpair] at h
    | pair a b =>
      cases ha : run k a x with
      | none => simp [run,ha] at hit
      | some y =>
        cases hb : run k b x with
        | none => simp [run,ha,hb] at hit
        | some z => simp [run,ha,hb] at hit; subst v; exact .pair (ih ha) (ih hb)
    | comp a b =>
      cases hb : run k b x with
      | none => simp [run,hb] at hit
      | some y => exact .comp (ih hb) (ih (by simpa [run,hb] using hit))
    | prec a b =>
      obtain ⟨p,n,h⟩ : ∃ p n, x = pair p n := ⟨_, _, (pair_unpair x).symm⟩
      subst x
      cases n with
      | zero => exact .base (ih (by simpa [run,unpair_pair] using hit))
      | succ n =>
        cases hp : run k (.prec a b) (pair p n) with
        | none => simp [run,unpair_pair,hp] at hit
        | some old => exact .stepRec (ih hp) (ih (by simpa [run,unpair_pair,hp] using hit))
    | search body =>
      obtain ⟨p,n,h⟩ : ∃ p n, x = pair p n := ⟨_, _, (pair_unpair x).symm⟩
      subst x
      cases hb : run k body (pair p n) with
      | none => simp [run,unpair_pair,hb] at hit
      | some y =>
        cases y with
        | zero => simp [run,unpair_pair,hb] at hit; subst v; exact .found (ih hb)
        | succ y => exact .skip (ih hb) (ih (by simpa [run,unpair_pair,hb] using hit))

/-- A finite Eval proof supplies a threshold beyond which every budget returns its exact answer. -/
theorem eventually_returns {c x v} (h : Eval c x v) : ∃ k, ∀ m ≥ k, run m c x = some v := by
  induction h with
  | zero x => exact ⟨1, fun m hm => by cases m <;> simp_all [run]⟩
  | succ x => exact ⟨1, fun m hm => by cases m <;> simp_all [run]⟩
  | left a b => exact ⟨1, fun m hm => by cases m <;> simp_all [run,unpair_pair]⟩
  | right a b => exact ⟨1, fun m hm => by cases m <;> simp_all [run,unpair_pair]⟩
  | pair _ _ ha hb | comp _ _ ha hb | stepRec _ _ ha hb | skip _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨max i j + 1, ?_⟩
    intro m hm; cases m with
    | zero => omega
    | succ m => simp [run,unpair_pair,hi m (by omega),hj m (by omega)]
  | base _ h | found _ h =>
    obtain ⟨i,hi⟩ := h
    refine ⟨i+1, ?_⟩
    intro m hm; cases m with
    | zero => omega
    | succ m => simp [run,unpair_pair,hi m (by omega)]

theorem returns_iff {c x v} : (∃ k, run k c x = some v) ↔ Eval c x v := by
  constructor
  · rintro ⟨k,h⟩; exact run_sound k h
  · intro h; obtain ⟨k,hk⟩ := eventually_returns h; exact ⟨k,hk k (by omega)⟩

theorem value_unique {c x v w} (hv : Eval c x v) (hw : Eval c x w) : v = w := by
  obtain ⟨i,hi⟩ := eventually_returns hv
  obtain ⟨j,hj⟩ := eventually_returns hw
  exact Option.some.inj ((hi (max i j) (by omega)).symm.trans (hj (max i j) (by omega)))

private theorem le_square (b : Nat) : b ≤ b*b := by
  cases b with
  | zero => decide
  | succ b => rw [Nat.mul_succ]; omega
private theorem pair_bounds (a b : Nat) : a ≤ pair a b ∧ b ≤ pair a b := by
  unfold pair
  exact if lt : a < b then by
    rw [if_pos lt]
    exact ⟨Nat.le_add_left _ _, Nat.le_trans (le_square b) (Nat.le_add_right _ _)⟩
  else by
    rw [if_neg lt]
    exact ⟨Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _), Nat.le_add_left _ _⟩


private theorem unpair_bounds (n : Nat) : (unpair n).1 ≤ n ∧ (unpair n).2 ≤ n := by
  have h := pair_bounds (unpair n).1 (unpair n).2
  rwa [pair_unpair] at h

-- If n < budget, each child code is below the next budget. The fallback is unreachable.
private def readCode : Nat → Nat → Code
  | 0, _ => .zero
  | _+1, 0 => .zero | _+1, 1 => .succ | _+1, 2 => .left | _+1, 3 => .right
  | k+1, n+4 =>
    let t := n/4
    let a := (unpair t).1
    let b := (unpair t).2
    match n%4 with
    | 0 => .pair (readCode k a) (readCode k b)
    | 1 => .prec (readCode k a) (readCode k b)
    | 2 => .comp (readCode k a) (readCode k b)
    | _ => .search (readCode k t)

def decode (n : Nat) : Code := readCode (n+1) n

private theorem read_encode (c : Code) (k : Nat) (h : encode c < k) : readCode k (encode c) = c := by
  have bounds (a b : Nat) : a ≤ pair a b ∧ b ≤ pair a b := by
    simpa only [unpair_pair] using unpair_bounds (pair a b)
  have div (a b : Nat) (hb : b < 4) : (4*a+b)/4 = a := by omega
  induction c generalizing k with
  | zero | succ | left | right => cases k with
    | zero => omega
    | succ k => rfl
  | pair a b ha hb | prec a b ha hb | comp a b ha hb =>
    cases k with
    | zero => omega
    | succ k =>
      have low := bounds (encode a) (encode b)
      simp only [encode] at h ⊢
      have ea := ha k (by omega)
      have eb := hb k (by omega)
      simp [readCode, unpair_pair, ea, eb, div]
  | search a ha =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [encode] at h ⊢
      have ea := ha k (by omega)
      simp [readCode, ea, div]

theorem decode_encode (c : Code) : decode (encode c) = c := read_encode c _ (by omega)

private theorem encode_read (k n : Nat) (h : n < k) : encode (readCode k n) = n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | n+4 =>
      have hu := unpair_bounds (n/4)
      have ha := ih (unpair (n/4)).1 (by omega)
      have hb := ih (unpair (n/4)).2 (by omega)
      have ht := ih (n/4) (by omega)
      have hm := Nat.mod_lt n (by decide : 0 < 4)
      have hd := Nat.mod_add_div n 4
      have cases : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
      rcases cases with hr | hr | hr | hr <;> simp [readCode,hr,encode,ha,hb,ht,pair_unpair] <;> omega

theorem encode_decode (n : Nat) : encode (decode n) = n := encode_read _ n (by omega)

/-- A single numerical input carries both the program and the argument in the repository's pairing. -/
def interpret (fuel input : Nat) : Option Nat :=
  run fuel (decode (unpair input).1) (unpair input).2

theorem interpret_value_iff (c : Code) (x v : Nat) :
    (∃ k, interpret k (pair (encode c) x) = some v) ↔ Eval c x v := by
  simpa [interpret,unpair_pair,decode_encode] using (returns_iff (c := c) (x := x) (v := v))

def duplicatedZero : Nat → Code
  | 0 => .zero
  | n+1 => .pair (duplicatedZero n) (duplicatedZero n)

theorem duplicated_zero_height (n h x : Nat) :
    run h (duplicatedZero n) x = if n < h then some 0 else none := by
  induction n generalizing h with
  | zero => cases h <;> simp [duplicatedZero,run]
  | succ n ih =>
    cases h with
    | zero => simp [run]
    | succ h =>
      rw [duplicatedZero,run,ih]
      by_cases fits : n < h <;> simp [fits,pair]

theorem cutoff_can_later_return (h x : Nat) :
    run h (duplicatedZero h) x = none ∧ run (h+1) (duplicatedZero h) x = some 0 := by
  simp [duplicated_zero_height]

theorem search_successor_times_out (h p n : Nat) : run h (.search .succ) (pair p n) = none := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [run]
    simp only [unpair_pair]
    cases h with
    | zero => rfl
    | succ k => exact ih (n+1)


/-- A reader receiving just one bounded report cannot correctly decide eventual return for all inputs. -/
theorem cutoff_report_insufficient (h : Nat) :
    ¬ ∃ answers : Option Nat → Prop, ∀ c x, answers (run h c x) ↔ ∃ v, Eval c x v := by
  rintro ⟨answers, correct⟩
  obtain ⟨low,high⟩ := cutoff_can_later_return h 0
  have yes := (correct (duplicatedZero h) 0).2 ⟨0,run_sound _ high⟩
  rw [low] at yes
  have never := correct (.search .succ) (pair 0 0)
  rw [search_successor_times_out] at never
  obtain ⟨v,hv⟩ := never.1 yes
  obtain ⟨k,hk⟩ := returns_iff.2 hv
  rw [search_successor_times_out] at hk
  contradiction

end ComputationReview.KleeneInterpreter
