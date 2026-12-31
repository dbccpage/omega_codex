import DiscreteCochainRetractionAndInvolutions
import Lean.Data.Json

/-!
# The host model, run

`Host.step` in `DiscreteCochainRetractionAndInvolutions.lean` is stated with
classical choice, so it cannot be run. `stepE` below can be, and names the reason
for each refusal; `stepE_eq_step` proves that it accepts the same moves with the
same results. `status_sound` says what each status means.

`main` reads cases as JSON lines, evaluates them with these definitions, and
prints each case with its `expected` answer. The Rust engine and the Python
boundary are then tested against the same file:

    lake env lean --run HostFixtures.lean < ../code/tests/fixtures/host_cases.jsonl

This checks the Rust code on those cases. It proves nothing about the Rust code.
The wire rules in `Wire` are an independent statement of what the engine accepts;
no theorem connects them to it.
-/

namespace SymbolGame001.Host
open SymbolGame001.Graph
universe u v

inductive Code where
  | stationaryCut | defectIncrease | nonzeroObstruction | dualNotCirculation
  | dualExceedsWeight | dualityGap | eventNotFound | unlicensedProblemMutation
  deriving DecidableEq

section
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

def recordE (g : Terms V E) (c : C1 E) (s : State V) (x : V → ℚ) (m : Option ℚ) : State V :=
  ⟨x, s.past ++ [s.values], if D g c x = 0 then some 0 else m⟩

/-- `step` with a reason for each refusal, in the order the Rust host checks. -/
def stepE [DecidableEq V] (g : Terms V E) (c : C1 E) (s : State V) : Move V E → Except Code (State V)
  | .cut x =>
      if x = s.values then .error .stationaryCut
      else if D g c s.values < D g c x then .error .defectIncrease
      else .ok (recordE g c s x s.minimum)
  | .verifyZero =>
      if D g c s.values = 0 then .ok (recordE g c s s.values s.minimum) else .error .nonzeroObstruction
  | .verifyDual y =>
      if ¬ ∀ v, balance g y v = 0 then .error .dualNotCirculation
      else if ¬ ∀ e, |y e| ≤ g.weight e then .error .dualExceedsWeight
      else if dot (residual g c s.values) y ≠ D g c s.values then .error .dualityGap
      else .ok (recordE g c s s.values (some (D g c s.values)))
  | .retract i =>
      match s.past[i]? with
      | some x => .ok (recordE g c s x s.minimum)
      | none => .error .eventNotFound
  | .assert _ _ => .error .unlicensedProblemMutation

omit [Fintype V] in
theorem recordE_eq (g : Terms V E) (c : C1 E) (s : State V) (x : V → ℚ) (m : Option ℚ) :
    recordE g c s x m = record g c s x m := by
  unfold recordE record; congr

/-- The runnable step is the step of the model, for every problem, state and move. -/
theorem stepE_eq_step [DecidableEq V] (g : Terms V E) (c : C1 E) (s : State V) (m : Move V E) :
    (stepE g c s m).toOption = step g c s m := by
  have hb : ∀ y v, @balance V E _ (Classical.decEq V) g y v = balance g y v := by
    intro y v; rw [Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›]
  cases m with
  | cut x =>
    by_cases h1 : x = s.values <;> by_cases h2 : D g c s.values < D g c x <;>
      simp [stepE, step, h1, h2, recordE_eq, Except.toOption, not_le.mpr, not_lt.mp]
  | verifyZero =>
    by_cases h : D g c s.values = 0 <;> simp [stepE, step, h, recordE_eq, Except.toOption]
  | verifyDual y =>
    by_cases h1 : ∀ v, balance g y v = 0 <;> by_cases h2 : ∀ e, |y e| ≤ g.weight e <;>
      by_cases h3 : dot (residual g c s.values) y = D g c s.values <;>
      simp [stepE, step, h1, h2, h3, hb, recordE_eq, Except.toOption]
  | retract i =>
    cases h : s.past[i]? <;> simp [stepE, step, h, recordE_eq, Except.toOption]
  | assert e q => rfl

inductive Status where | «open» | obstructed | obstructedAtMinimum | solved
  deriving DecidableEq

def status (g : Terms V E) (c : C1 E) (s : State V) : Status :=
  if D g c s.values = 0 then .solved
  else match s.minimum with
    | none => .open
    | some q => if q = D g c s.values then .obstructedAtMinimum else if 0 < q then .obstructed else .open

/-- What each status means about the problem. `open` claims nothing. -/
def Status.Means (g : Terms V E) (c : C1 E) (s : State V) : Status → Prop
  | .solved => Exact g c
  | .obstructedAtMinimum => ¬ Exact g c ∧ Phi g c (D g c s.values)
  | .obstructed => ¬ Exact g c ∧ ¬ Phi g c (D g c s.values)
  | .open => True

/-- No sequence of moves, accepted or refused, reaches a status that is false. -/
theorem status_sound (g : Terms V E) (c : C1 E) (ms : List (Move V E)) :
    (status g c (run g c ms)).Means g c (run g c ms) := by
  have hs := run_sound g c ms
  generalize run g c ms = s at hs
  have hpos : ∀ q, Phi g c q → 0 < q → ¬ Exact g c := fun q hq h he =>
    h.ne' (phi_unique g c hq (exact_zero_cost g c he))
  unfold status
  split_ifs with h0
  · exact (phi_zero_iff_exact g c).1 ⟨⟨_, h0⟩, cost_nonneg g c⟩
  · cases hm : s.minimum with
    | none => trivial
    | some q =>
      have hq := hs q hm
      dsimp only
      split_ifs with h1 h2
      · subst h1
        exact ⟨hpos _ hq (lt_of_le_of_ne (cost_nonneg g c _) (Ne.symm h0)), hq⟩
      · exact ⟨hpos _ hq h2, fun h => h1 (phi_unique g c hq h)⟩
      · trivial

/-- Replaying a log is playing its moves in order, so a prefix gives the state
from which the rest is played. -/
theorem run_append (g : Terms V E) (c : C1 E) (a b : List (Move V E)) :
    run g c (a ++ b) = b.foldl (next g c) (run g c a) := by
  simp [run, List.foldl_append]

/-- Dropping a refused move from a log changes no later state. -/
theorem refused_move_is_inert (g : Terms V E) (c : C1 E) (a b : List (Move V E)) (m : Move V E)
    (h : step g c (run g c a) m = none) : run g c (a ++ m :: b) = run g c (a ++ b) := by
  rw [run_append, run_append, List.foldl_cons]
  congr 1
  simp [next, h]
end

end SymbolGame001.Host

namespace Wire
open Lean SymbolGame001 SymbolGame001.Graph SymbolGame001.Host

def readRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [a] => (fun n : Int => (n : ℚ)) <$> a.toInt?
  | [a, b] => do
      let n ← a.toInt?
      let d ← b.toNat?
      if d = 0 then none else some (mkRat n d)
  | _ => none

/-- A rational literal is accepted only in the spelling the value prints as. -/
def parseRat (limit : Nat) (s : String) : Option ℚ :=
  (readRat s).filter fun q => s.length ≤ limit ∧ toString q = s

theorem parseRat_spelling {limit : Nat} {s : String} {q : ℚ} (h : parseRat limit s = some q) :
    toString q = s := by
  simp only [parseRat, Option.filter_eq_some_iff, decide_eq_true_eq] at h
  exact h.2.2

/-- One value has one accepted spelling. -/
theorem parseRat_injective {k l : Nat} {s t : String} {q : ℚ}
    (hs : parseRat k s = some q) (ht : parseRat l t = some q) : s = t := by
  rw [← parseRat_spelling hs, ← parseRat_spelling ht]

def maxVertices := 64
def maxEdges := 256
def maxName := 64
def maxInput := 96
def maxInputTotal := 4096
def maxLiteral := 8300

def nameOk (s : String) : Bool :=
  0 < s.length && s.length ≤ maxName && s.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '-'

structure Problem where
  names : Array String
  n : Nat
  m : Nat
  g : Terms (Fin n) (Fin m)
  c : C1 (Fin m)

def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
def str (j : Json) : Option String := j.getStr?.toOption
def arr (j : Json) : Option (Array Json) := j.getArr?.toOption
def rats (limit : Nat) (j : Json) : Option (Array ℚ) := do
  (← arr j).mapM fun x => do parseRat limit (← str x)

/-- Everything a problem must satisfy. The last test builds `Terms`, so an
accepted problem has the hypotheses of every theorem above. -/
def problem (j : Json) : Option Problem := do
  guard ((← str (← field j "schema")) = "sg.problem/v1")
  guard (nameOk (← str (← field j "problem_id")))
  let names ← (← arr (← field j "vertices")).mapM str
  guard (0 < names.size ∧ names.size ≤ maxVertices ∧ names.all nameOk ∧ names.toList.Nodup)
  let edges ← arr (← field j "edges")
  guard (edges.size ≤ maxEdges)
  let weights ← edges.mapM fun e => do parseRat maxLiteral (← str (← field e "weight"))
  let claims ← rats maxLiteral (← field j "claims")
  guard (claims.size = edges.size)
  let lengths := (weights ++ claims).map fun q => (toString q).length
  guard (lengths.all (· ≤ maxInput) ∧ lengths.sum ≤ maxInputTotal)
  let index (e : Json) (k : String) : Option (Fin names.size) := do names.finIdxOf? (← str (← field e k))
  let us ← edges.mapM (index · "u")
  let vs ← edges.mapM (index · "v")
  if hn : 0 < names.size then
    let zero : Fin names.size := ⟨0, hn⟩
    let src : Fin edges.size → Fin names.size := fun e => us.getD e zero
    let dst : Fin edges.size → Fin names.size := fun e => vs.getD e zero
    let weight : Fin edges.size → ℚ := fun e => weights.getD e 0
    if h : (∀ e, src e ≠ dst e) ∧ (∀ e f, src e = src f → dst e = dst f → e = f) ∧ ∀ e, 0 < weight e then
      some ⟨names, _, _, ⟨src, dst, weight, h.1, h.2.1, h.2.2⟩, fun e => claims.getD e 0⟩
    else none
  else none

def codeText : Code → String
  | .stationaryCut => "STATIONARY_CUT" | .defectIncrease => "DEFECT_INCREASE"
  | .nonzeroObstruction => "NONZERO_OBSTRUCTION" | .dualNotCirculation => "DUAL_NOT_CIRCULATION"
  | .dualExceedsWeight => "DUAL_EXCEEDS_WEIGHT" | .dualityGap => "DUALITY_GAP"
  | .eventNotFound => "EVENT_NOT_FOUND" | .unlicensedProblemMutation => "UNLICENSED_PROBLEM_MUTATION"

def statusText : Status → String
  | .open => "OPEN" | .obstructed => "OBSTRUCTED"
  | .obstructedAtMinimum => "OBSTRUCTED_AT_MINIMUM" | .solved => "SOLVED"

def ratJson (q : ℚ) : Json := toString q

def view (p : Problem) (s : State (Fin p.n)) : List (String × Json) :=
  [("section", .arr ((List.finRange p.n).map fun v => ratJson (s.values v)).toArray),
   ("defect", ratJson (D p.g p.c s.values)),
   ("certified_minimum", (s.minimum.map ratJson).getD .null),
   ("status", statusText (status p.g p.c s))]

/-- Read a move. The model's moves have the right number of values by their type,
so a wrong count is refused here. A retract names the event by its number. -/
def move (p : Problem) (j : Json) : Option (Except String (Move (Fin p.n) (Fin p.m))) := do
  let values (k : String) (size : Nat) : Option (Except String (Array ℚ)) := do
    let xs ← rats maxLiteral (← field j k)
    return if xs.size = size then .ok xs else .error "DIMENSION_MISMATCH"
  match ← str (← field j "op") with
  | "cut" => return (← values "section" p.n).map fun xs => .cut fun v => xs.getD v 0
  | "verify_zero" => return .ok .verifyZero
  | "verify_dual" => return (← values "dual" p.m).map fun ys => .verifyDual fun e => ys.getD e 0
  | "retract" => return .ok (.retract ((← (← field j "event").getNat?.toOption) - 1))
  | "assert" => return if h : 0 < p.m then .ok (.assert ⟨0, h⟩ 0) else .error "UNLICENSED_PROBLEM_MUTATION"
  | _ => none

/-- Values are stored as arrays between moves, so long games stay cheap to run. -/
def settle {n : Nat} (s : State (Fin n)) : State (Fin n) :=
  let xs := Array.ofFn s.values
  { s with values := fun v => xs.getD v 0 }

theorem settle_eq {n : Nat} (s : State (Fin n)) : settle s = s := by
  have h : (fun v : Fin n => (Array.ofFn s.values).getD v 0) = s.values := by
    funext v; simp [Array.getD]
  simp only [settle, h]

def play (p : Problem) (moves : Array Json) : Option (Array Json) := do
  let start : State (Fin p.n) := ⟨0, [], if D p.g p.c 0 = 0 then some 0 else none⟩
  let mut s := start
  let mut out := #[Json.mkObj (view p s)]
  for j in moves do
    let answer := (← move p j).bind fun m => (stepE p.g p.c s m).mapError codeText
    match answer with
    | .ok t => s := settle t; out := out.push (Json.mkObj (("refusal", .null) :: view p s))
    | .error e => out := out.push (Json.mkObj (("refusal", e) :: view p s))
  return out

def evaluate (j : Json) : Option Json := do
  if let some r := field j "rational" then return (parseRat maxLiteral (← str r)).isSome
  match problem (← field j "problem") with
  | none => return "INVALID_PROBLEM"
  | some p => return .arr (← play p (← arr (← field j "moves")))

end Wire

def main : IO Unit := do
  let input ← IO.getStdin
  let mut line ← input.getLine
  while !line.isEmpty do
    let some j := (Lean.Json.parse line).toOption | throw (IO.userError s!"not JSON: {line}")
    let some answer := Wire.evaluate j | throw (IO.userError s!"not a case: {line}")
    IO.println (j.setObjVal! "expected" answer).compress
    line ← input.getLine
