import Std

namespace FiniteProjection

-- Bit j labels site j (0 through 4). Matrix entries and expectations are scaled by 32.
def words := List.range 32

def bit (x j : Nat) := (x / 2 ^ j) % 2

def action (x : Nat) : Nat :=
  ((List.range 5).map fun j => bit x j * bit x ((j + 1) % 5)).sum % 2

def sign (q : Nat) : Int := if q % 2 = 0 then 1 else -1

inductive Preparation where | graph | mixed

def density : Preparation → Nat → Nat → Int
  | .graph, x, y => sign (action x) * sign (action y)
  | .mixed, x, y => if x = y then 1 else 0

def weight (mask : Nat) := ((List.range 5).map (bit mask)).sum

def regions := words.filter fun mask => 1 ≤ weight mask && weight mask ≤ 2

def retainedWords (mask : Nat) := words.filter fun a => a &&& mask == a

/-- Tracing over the common outside word. Inputs a and b have support in mask. -/
def entry (s : Preparation) (mask a b : Nat) : Int :=
  ((words.filter fun x => x &&& mask == a).map fun x =>
    density s x (x ^^^ a ^^^ b)).sum

abbrev Report := List Int

def entries (f : Nat → Nat → Nat → Int) : Report := regions.flatMap fun mask =>
  let localWords := retainedWords mask
  localWords.flatMap fun a => localWords.map fun b => f mask a b

def report (s : Preparation) := entries (entry s)

def mixedEntries := entries fun mask a b =>
  if a = b then (32 / (2 ^ weight mask) : Nat) else (0 : Int)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem report_shape : regions.length = 15 ∧ mixedEntries.length = 180 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The diagonal has weight 16 at a singleton and 8 at a pair. All off-diagonals vanish. -/
theorem action_marginals : report .graph = mixedEntries ∧ report .mixed = mixedEntries := by decide

theorem equal_reports : report .graph = report .mixed :=
  action_marginals.1.trans action_marginals.2.symm

def stabilizer (j : Fin 5) (s : Preparation) : Int :=
  (words.map fun x => sign (bit x ((j.val + 4) % 5) + bit x ((j.val + 1) % 5)) *
    density s x (x ^^^ (2 ^ j.val))).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stabilizer_values : ∀ j : Fin 5, stabilizer j .graph = 32 ∧ stabilizer j .mixed = 0 := by decide

theorem no_stabilizer_from_report (j : Fin 5) :
    ¬ ∃ f : Report → Int, ∀ s, f (report s) = stabilizer j s := by
  rintro ⟨f, predicts⟩
  have h := congrArg f equal_reports
  rw [predicts, predicts, (stabilizer_values j).1, (stabilizer_values j).2] at h
  exact (by decide : (32 : Int) ≠ 0) h

def Reached {X R : Type} (q : X → R) := {r : R // ∃ x, q x = r}

def reached {X R : Type} (q : X → R) (x : X) : Reached q := ⟨q x, x, rfl⟩

/-- A supplied representative of each reached report constructs the induced future readout. -/
theorem future_factors_iff {X R Y : Type} (q : X → R) (future : X → Y)
    (pick : (r : Reached q) → {x : X // q x = r.val}) :
    (∃ f : Reached q → Y, ∀ x, f (reached q x) = future x) ↔
    (∀ x y, q x = q y → future x = future y) := by
  constructor
  · rintro ⟨f, hf⟩ x y h
    have h' : reached q x = reached q y := Subtype.ext h
    exact (hf x).symm.trans ((congrArg f h').trans (hf y))
  · intro stable
    exact ⟨fun r => future (pick r).val, fun x => stable _ x (pick (reached q x)).property⟩

#print axioms report_shape
#print axioms action_marginals
#print axioms equal_reports
#print axioms stabilizer_values
#print axioms no_stabilizer_from_report
#print axioms future_factors_iff
end FiniteProjection
