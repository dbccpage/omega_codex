set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-
Choice-free finite checks for prefix budgets, guarded updates, query gaps,
correction-window ticks, planner receipts, latency clips, and partition fixtures.
Empty import closure.
The depth-2 query fixture stays at the query-budget result.
The three-window obstruction stays at the overlap result.
Report-only acceptance stays at the report floor.
Named refusal enumerations, the process clock, and the large searches are not restated as checked identities.
-/

namespace GuardedQuery

structure BStep where
  remaining : Nat
  charge : Nat
deriving DecidableEq

def rustReject (before remaining charge : Nat) : Bool :=
  remaining > before || charge > before - remaining

def sumReject (before remaining charge : Nat) : Bool :=
  remaining + charge > before

def bandOk : Bool :=
  (List.range 8).all fun b =>
    (List.range 8).all fun r =>
      (List.range 8).all fun c => rustReject b r c == sumReject b r c

theorem reject_band : bandOk = true := by
  decide

def runRustGo (spent before : Nat) : List BStep → Option Nat
  | [] => some spent
  | s :: rest =>
    if rustReject before s.remaining s.charge then none
    else runRustGo (spent + s.charge) s.remaining rest

def runSumGo (initial spent before : Nat) : List BStep → Option Nat
  | [] => some spent
  | s :: rest =>
    if sumReject before s.remaining s.charge then none
    else
      let spent' := spent + s.charge
      if spent' + s.remaining <= initial then runSumGo initial spent' s.remaining rest else none

def runRust (initial : Nat) (steps : List BStep) : Option Nat :=
  runRustGo 0 initial steps

def runSum (initial : Nat) (steps : List BStep) : Option Nat :=
  runSumGo initial 0 initial steps

def liftSteps : List BStep :=
  [⟨5, 0⟩, ⟨4, 1⟩, ⟨4, 0⟩, ⟨2, 1⟩]

theorem empty_trace : runRust 0 [] = some 0 ∧ runSum 0 [] = some 0 := by
  decide

theorem lift_trace :
    runRust 5 liftSteps = some 2 ∧ runSum 5 liftSteps = some 2 ∧
      0 + 5 <= 5 ∧ 1 + 4 <= 5 ∧ 1 + 4 <= 5 ∧ 2 + 2 <= 5 := by
  decide

theorem violating_step :
    runRust 5 [⟨4, 2⟩] = none ∧ runSum 5 [⟨4, 2⟩] = none ∧
      rustReject 5 4 2 = true ∧ sumReject 5 4 2 = true := by
  decide

def guarded {α : Type} (state : α) (word : List α) (step : α → α → α) (safe : α → Bool) : Option α :=
  if !safe state then none
  else some (word.foldl (fun s a =>
    let proposed := step a s
    if safe proposed then proposed else s) state)

def overwrite (action _state : Bool × Bool) : Bool × Bool :=
  action

def notBlocked (p : Bool × Bool) : Bool :=
  p != (true, true)

theorem guarded_blocked :
    guarded (false, false) [(true, true)] overwrite notBlocked = some (false, false) := by
  decide

theorem guarded_admitted :
    guarded (false, false) [(true, true), (true, false), (true, true)] overwrite notBlocked =
      some (true, false) := by
  decide

theorem guarded_invalid :
    guarded (1 : Nat) [0] (fun _ _ => (0 : Nat)) (fun s => s == 0) = none := by
  decide

theorem case_product : 27 * 27 * 8 * 3 * (1 + 2 + 4 + 8) = 262440 ∧ 1 + 2 + 4 + 8 = 15 := by
  decide

def lastTick (initial growth margin horizon : Nat) : Option Nat :=
  if initial >= margin then none
  else if growth == 0 then some horizon
  else
    let last := (margin - initial - 1) / growth
    some (if last >= horizon then horizon else last)

theorem obstruction_gap :
    ((5 : Int) - (-1) = 6) ∧ (decide (6 > 5) = true) ∧ (decide (6 > 6) = false) ∧
      ((-1 : Int) <= 5) = true := by
  decide

theorem permission_split :
    false == false ∧ false != true ∧ true != false := by
  decide

theorem window_ticks :
    lastTick 1 2 14 100 = some 6 ∧ lastTick 1 2 13 100 = some 5 ∧
      lastTick 1 2 14 5 = some 5 ∧ lastTick 1 2 1 100 = none ∧
      lastTick 0 0 1 0 = some 0 := by
  decide

theorem duration_sums :
    2 + 1 = 3 ∧ 2 + 4 = 6 ∧ 1 + 2 * 3 = 7 ∧ 1 + 2 * 6 = 13 ∧
      7 < 14 ∧ 13 < 14 ∧ (decide (13 < 13) = false) := by
  decide

inductive Reason where
  | initialUnsafe
  | unknown
  | unsupported
  | budget
  | invariant
  | missedGoal
deriving DecidableEq

inductive Decision where
  | accepted (finalState spent : Nat)
  | refused (reason : Reason)
deriving DecidableEq

def costOf : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 0

def stepTo : Nat → Nat → Option Nat
  | 0, 0 => some 1
  | 1, 0 => some 1
  | 1, 1 => some 2
  | 2, 0 => some 2
  | 2, 1 => some 2
  | _, _ => none

def planGo (safe goal : Nat → Bool) (budget current spent : Nat) : List Nat → Decision
  | [] => if goal current then Decision.accepted current spent else Decision.refused Reason.missedGoal
  | a :: rest =>
    if a >= 2 then Decision.refused Reason.unknown
    else
      match stepTo current a with
      | none => Decision.refused Reason.unsupported
      | some nxt =>
        let spent' := spent + costOf a
        if spent' > budget then Decision.refused Reason.budget
        else if nxt >= 3 || !safe nxt then Decision.refused Reason.invariant
        else planGo safe goal budget nxt spent' rest

def plan (safe goal : Nat → Bool) (initial budget : Nat) (actions : List Nat) : Decision :=
  if initial >= 3 || !safe initial then Decision.refused Reason.initialUnsafe
  else planGo safe goal budget initial 0 actions

def safeAll : Nat → Bool
  | 0 | 1 | 2 => true
  | _ => false

def goalTwo : Nat → Bool
  | 2 => true
  | _ => false

def safeDropTwo : Nat → Bool
  | 2 => false
  | n => safeAll n

def goalNone : Nat → Bool :=
  fun _ => false

def safeDropZero : Nat → Bool
  | 0 => false
  | n => safeAll n

theorem plan_accepted : plan safeAll goalTwo 0 3 [0, 1] = Decision.accepted 2 3 := by
  decide

theorem plan_refusals :
    plan safeAll goalTwo 0 2 [0, 1] = Decision.refused Reason.budget ∧
      plan safeDropTwo goalTwo 0 3 [0, 1] = Decision.refused Reason.invariant ∧
      plan safeAll goalNone 0 3 [0, 1] = Decision.refused Reason.missedGoal ∧
      plan safeAll goalTwo 0 3 [1] = Decision.refused Reason.unsupported ∧
      plan safeDropZero goalTwo 0 3 [] = Decision.refused Reason.initialUnsafe ∧
      plan safeAll goalTwo 0 3 [9] = Decision.refused Reason.unknown := by
  decide

theorem forged_spent : (3 : Nat) ≠ 0 ∧ costOf 0 + costOf 1 = 3 := by
  decide

def clip (tick lag : Nat) : Nat :=
  tick - lag

def skip (tick lag : Nat) : Option Nat :=
  if tick >= lag then some (tick - lag) else none

theorem clip_skip :
    clip 3 5 = 0 ∧ skip 3 5 = none ∧ skip 5 5 = some 0 ∧ skip 6 5 = some 1 := by
  decide

theorem profile_cost :
    ((44 : Int) - 40 = 4) ∧ ((-1 : Int) - (-2) = 1) ∧ 4 + 1 = 5 ∧
      5 < 40 ∧ 5 < 45 ∧ 2 * 5 * 2 = 1 * 5 * 4 ∧ 0 * 5 = 0 ∧
      2 * 1 * 5 = 2 * 5 * 1 := by
  decide

def findKey {α : Type} [DecidableEq α] (xs : List α) (target : α) : Option Nat :=
  (xs.zipIdx).foldl (fun acc p =>
    match acc with
    | some _ => acc
    | none => if p.fst == target then some p.snd else none) none

def initialClasses (reports : List Nat) : List Nat :=
  (reports.foldl (fun acc r =>
    let ids : List Nat := acc.fst
    let seen : List Nat := acc.snd
    match findKey seen r with
    | some i => (ids ++ [i], seen)
    | none => (ids ++ [seen.length], seen ++ [r])) (([], []) : List Nat × List Nat)).fst

def successors (classes : List Nat) (updates : List (List Nat)) (state : Nat) : List Nat :=
  updates.map fun row => classes.getD (row.getD state 0) 0

def refineOnce (classes : List Nat) (updates : List (List Nat)) : List Nat :=
  ((List.range classes.length).foldl (fun acc i =>
    let ids : List Nat := acc.fst
    let seen : List (Nat × List Nat) := acc.snd
    let sig := (classes.getD i 0, successors classes updates i)
    match findKey seen sig with
    | some k => (ids ++ [k], seen)
    | none => (ids ++ [seen.length], seen ++ [sig])) (([], []) : List Nat × List (Nat × List Nat))).fst

def refineFuel (classes : List Nat) (updates : List (List Nat)) : Nat → List Nat
  | 0 => classes
  | n + 1 =>
    let next := refineOnce classes updates
    if next == classes then classes else refineFuel next updates n

def partition (reports : List Nat) (updates : List (List Nat)) : List Nat :=
  refineFuel (initialClasses reports) updates 6

theorem partition_identity :
    partition [0, 0, 1, 1] [[0, 1, 2, 3]] = [0, 0, 1, 1] := by
  decide

theorem partition_swap :
    partition [0, 0, 1, 1] [[0, 1, 2, 3], [0, 2, 1, 3]] = [0, 1, 2, 3] := by
  decide

theorem partition_split :
    partition [0, 0, 0, 1] [[1, 1, 3, 3], [0, 2, 2, 3]] = [0, 1, 2, 3] := by
  decide

theorem partition_reports :
    partition [3, 4, 3] [] = [0, 1, 0] ∧ partition [] [[]] = [] := by
  decide

theorem memory_bits :
    2 ^ 0 = 1 ∧ 1 < 2 ∧ 2 ^ 1 = 2 ∧ 2 < 4 ∧ 2 ^ 2 = 4 ∧
      ([] : List Nat).length = 0 ∧ ([42] : List Nat).length = 1 ∧ 1 <= 2 ^ 0 := by
  decide

theorem invalid_rows :
    (([] : List Nat).length == 1) = false ∧ (1 < 1) = false ∧ (1 >= 1) = true := by
  decide

theorem intervention_bounds :
    2 + 4 = 6 ∧ (9 : Nat) < 10 ∧ ((10 : Nat) < 10) = false ∧
      ((-1 : Int) < 0) = true ∧ (6 : Nat) > 5 := by
  decide

inductive Atom where
  | const (b : Bool)
  | first
  | second
  | neg (q : Atom)
  | both (l r : Atom)
deriving DecidableEq

def evalOld : Atom → Bool → Bool → Option Bool
  | Atom.const b, _, _ => some b
  | Atom.first, x, _ => some x
  | Atom.second, _, _ => none
  | Atom.neg q, x, y => (evalOld q x y).map (fun b => !b)
  | Atom.both l r, x, y =>
    match evalOld l x y, evalOld r x y with
    | some a, some b => some (a && b)
    | _, _ => none

def evalExp (q : Atom) (x y : Bool) : Option Bool :=
  match q with
  | Atom.second => some y
  | other => evalOld other x y

theorem old_first :
    evalOld Atom.first false false = evalOld Atom.first false true ∧
      evalOld Atom.first true false = evalOld Atom.first true true ∧
      evalOld Atom.first false true = some false ∧
      evalOld Atom.first true false = some true := by
  decide

theorem expanded_second :
    evalOld Atom.second false true = none ∧
      evalExp Atom.second false true = some true ∧
      evalExp Atom.second false false = some false ∧
      evalExp (Atom.both (Atom.const false) Atom.second) false true = none := by
  decide

def samples : List Atom :=
  [Atom.const false, Atom.const true, Atom.first, Atom.neg Atom.first,
   Atom.both Atom.first (Atom.const true)]

theorem sample_ignore :
    (samples.all fun q =>
      (evalOld q false false == evalOld q false true) &&
        (evalOld q true false == evalOld q true true)) = true := by
  decide

def within (a b tol : Int) : Bool :=
  let d := if a >= b then a - b else b - a
  d <= tol

theorem comparison_gaps :
    within 0 0 0 = true ∧ within 0 1 0 = false ∧ within 0 1 1 = true ∧
      within 0 3 2 = false ∧ within 0 3 4 = true ∧ within 2 2 0 = true ∧
      within 2 3 0 = false := by
  decide

theorem wide_gap :
    ((1 : Nat) <<< 200) + ((1 : Nat) <<< 200) = (1 <<< 201) ∧
      (1 <<< 201) - 1 < (1 <<< 201) := by
  decide

def bridgeOk (table : Bool × Bool) (obs : List (Bool × Bool)) : Bool :=
  obs.all fun p => (if p.fst then table.snd else table.fst) == p.snd

def bridges (obs : List (Bool × Bool)) : List (Bool × Bool) :=
  [(false, true), (true, false)].filter (fun t => bridgeOk t obs)

theorem bridge_tables :
    bridges [] = [(false, true), (true, false)] ∧
      bridges [(false, true)] = [(true, false)] := by
  decide

theorem retained_weight : ([1, 3].getD 1 0 = 3) ∧ ([3, 1].getD 1 0 = 1) := by
  decide

def contains0 (xs : List Nat) : Bool :=
  xs.any (fun x => x == 0)

theorem transport_zero : contains0 [] = false ∧ contains0 [0] = true := by
  decide

def functional (xs : List (Bool × Bool)) : Bool :=
  xs.all fun p => xs.all fun q => p.fst != q.fst || p.snd == q.snd

theorem mark_collision :
    functional [(false, false), (false, true)] = false ∧
      functional [(false, true)] = true := by
  decide

def highSet (n : Nat) : Bool :=
  ((n >>> 1) &&& 1) == 1

theorem high_bit_count : ((List.range 4).filter highSet).length = 2 := by
  decide

def distinct (xs : List Nat) : Nat :=
  (xs.foldl (fun seen x => if seen.contains x then seen else seen ++ [x]) []).length

theorem one_root : distinct [0, 0, 0] = 1 ∧ ([0, 0, 0] : List Nat).length = 3 := by
  decide

def present (bits i : Nat) : Bool :=
  ((bits >>> (3 - i)) &&& 1) == 1

def allFour (bits : Nat) : Bool :=
  (List.range 4).all (present bits)

def contract (decideMask : Nat → Bool) : Bool :=
  (List.range 16).all fun bits => !decideMask bits || allFour bits

theorem terminal_masks :
    contract (fun _ => true) = false ∧ contract allFour = true ∧
      contract (fun _ => false) = true := by
  decide

theorem negative_tolerance : ((-1 : Int) < 0) = true ∧ ([] : List Int).length = 0 := by
  decide

def bitAt (n i : Nat) : Bool :=
  ((n >>> (2 - i)) &&& 1) == 1

def tableBit (table slot : Nat) : Bool :=
  if slot == 0 then ((table >>> 1) &&& 1) == 1 else (table &&& 1) == 1

def decoderExists (reports question : Nat) : Bool :=
  (List.range 4).any fun table =>
    (List.range 3).all fun i =>
      let slot := if bitAt reports i then 1 else 0
      tableBit table slot == bitAt question i

def hasCollision (reports question : Nat) : Bool :=
  (List.range 3).any fun i =>
    (List.range 3).any fun j =>
      bitAt reports i == bitAt reports j && bitAt question i != bitAt question j

def decoderCensus : Bool :=
  (List.range 8).all fun reports =>
    (List.range 8).all fun question =>
      decoderExists reports question == !hasCollision reports question

theorem decoder_census : decoderCensus = true ∧ 8 * 8 = 64 := by
  decide

end GuardedQuery
