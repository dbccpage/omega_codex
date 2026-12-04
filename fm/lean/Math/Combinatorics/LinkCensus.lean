/-!
# Link census on incidence poles

The census in the route-foundation note
`dag/derivations/01_pregenesis/owe_05/evidence/der_9150/route-foundation-fable.answer.md`.
Poles are `0 .. 2*k`. A presentation is any subset of the unordered pairs.
It is faithful when the two poles of each incidence stay in different classes.
It is two-point when it is faithful and has exactly two classes.
The triple is `(total, faithful, two-point)`. This is a count of a finite set.
It is not a minimum: no cost measure is fixed.
-/

set_option autoImplicit false

namespace OmegaCodex.LinkCensus

def edgesOf (k : Nat) : List (Nat × Nat) :=
  (List.range (2 * k)).flatMap fun a =>
    ((List.range (2 * k)).filter fun b => a < b).map fun b => (a, b)

def get (parent : List Nat) (x : Nat) : Nat :=
  parent.getD x x

def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAt xs i v

def findF (fuel : Nat) (parent : List Nat) (x : Nat) : Nat :=
  match fuel with
  | 0 => x
  | f + 1 =>
    let p := get parent x
    if p = x then x else findF f parent p

def unite (parent : List Nat) (a b : Nat) : List Nat :=
  let ra := findF parent.length parent a
  let rb := findF parent.length parent b
  if ra = rb then parent else setAt parent ra rb

def applyMask (k mask : Nat) : List Nat :=
  (List.range (edgesOf k).length).zip (edgesOf k) |>.foldl (fun parent (i, e) =>
      if mask.testBit i then unite parent e.1 e.2 else parent)
    (List.range (2 * k))

def faithful (k : Nat) (parent : List Nat) : Bool :=
  (List.range k).all fun j =>
    findF parent.length parent (2 * j) != findF parent.length parent (2 * j + 1)

def classCount (parent : List Nat) : Nat :=
  (List.range parent.length).countP fun x => get parent x = x

/-- `fuel` presentations, starting at mask `i`. -/
def censusFrom (k fuel i tot faith two : Nat) : Nat × Nat × Nat :=
  match fuel with
  | 0 => (tot, faith, two)
  | f + 1 =>
    let parent := applyMask k i
    let ok := faithful k parent
    censusFrom k f (i + 1) (tot + 1) (faith + bif ok then 1 else 0)
      (two + bif ok && classCount parent = 2 then 1 else 0)

def census (k : Nat) : Nat × Nat × Nat :=
  let n := (edgesOf k).length
  censusFrom k (2 ^ n) 0 0 0 0

theorem census_k1 : census 1 = (2, 1, 1) := by
  decide

theorem census_k2 : census 2 = (64, 7, 2) := by
  decide

theorem censusFrom_total (k fuel i tot faith two : Nat) :
    (censusFrom k fuel i tot faith two).1 = tot + fuel := by
  induction fuel generalizing i tot faith two with
  | zero => rfl
  | succ f ih =>
    simp [censusFrom, ih]
    omega

theorem edges_k3 : (edgesOf 3).length = 15 := by
  decide

theorem census_k3_total : (census 3).1 = 32768 := by
  rw [census, edges_k3, censusFrom_total]

end OmegaCodex.LinkCensus
