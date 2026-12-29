module

public import LGGR.Report

@[expose] public section

/-! Volume IX, §3. Coordinates are the upper and lower outer-edge parities.
Flipping the common chord toggles both faces. An outer flip toggles one face. -/

namespace LGGR.ChordSquare

abbrev Faces := Bool × Bool

def faces (outer : Faces) (chord : Bool) : Faces :=
  (xor outer.1 chord, xor outer.2 chord)

def applyEdit (s e : Faces) : Faces := (xor s.1 e.1, xor s.2 e.2)

abbrev flat (s : Faces) : Prop := s = (false, false)

/-- A. With only the chord editable, the two possible edits clear different faces. -/
theorem separate_repairs :
    (∃ c, (faces (true, false) c).1 = false) ∧
    (∃ c, (faces (true, false) c).2 = false) ∧
    ¬ ∃ c, flat (faces (true, false) c) := by decide

/-- B. With the chord and one lower edge permitted, either first flip breaks the
initially flat lower face. Flipping both clears both faces. -/
theorem repair_via_regression :
    let s : Faces := (true, false)
    let chord : Faces := (true, true)
    let lower : Faces := (false, true)
    (applyEdit s chord).2 = true ∧ (applyEdit s lower).2 = true ∧
      flat (applyEdit (applyEdit s chord) lower) := by decide

/-- C. Applying one parity change to both hidden completions cannot clear both. -/
theorem no_common_edit (outer e : Faces) :
    ¬ (flat (applyEdit (faces outer false) e) ∧ flat (applyEdit (faces outer true) e)) := by
  obtain ⟨a,b⟩ := outer
  obtain ⟨x,y⟩ := e
  cases a <;> cases b <;> cases x <;> cases y <;> decide

/-- With one editable outer edge per face, these are the unit flip counts. -/
def outerCost (e : Faces) : Nat := e.1.toNat + e.2.toNat

theorem same_minimum_different_edits (c : Bool) :
    let s := faces (true, false) c
    (∃ e, flat (applyEdit s e) ∧ outerCost e = 1) ∧
      ∀ e, flat (applyEdit s e) → 1 ≤ outerCost e := by
  refine ⟨⟨faces (true, false) c, ?_⟩, ?_⟩
  · cases c <;> decide
  · rintro ⟨x,y⟩
    cases c <;> cases x <;> cases y <;> decide

inductive Instrument where
  | chord | upper | lower
  deriving DecidableEq

def answer (outer : Faces) (c : Bool) : Instrument → Bool
  | .chord => c
  | .upper => (faces outer c).1
  | .lower => (faces outer c).2

theorem read_separates (outer : Faces) (i : Instrument) :
    answer outer false i ≠ answer outer true i := by
  obtain ⟨a,b⟩ := outer
  cases a <;> cases b <;> cases i <;> decide

/-- A finite deterministic read policy, terminating in an edit. -/
inductive Policy (Edit : Type) where
  | stop (e : Edit)
  | read (i : Instrument) (next : Bool → Policy Edit)

def Policy.run {E : Type} (outer : Faces) (price : Instrument → Nat) (c : Bool) :
    Policy E → Nat × E
  | .stop e => (0, e)
  | .read i next =>
    let r := (next (answer outer c i)).run outer price c
    (price i + r.1, r.2)

def worst {E : Type} (outer : Faces) (price : Instrument → Nat) (p : Policy E) : Nat :=
  max (p.run outer price false).1 (p.run outer price true).1

/-- D. On two feasible completions, take `good` to specify minimum admissible
edits. Disjointness forces a first read. Each instrument distinguishes the
completions, hence any cheapest instrument attains the worst-case minimum. -/
theorem cheapest_read {E : Type} (outer : Faces) (price : Instrument → Nat)
    (cheap : Instrument) (least : ∀ i, price cheap ≤ price i)
    (good : Bool → E → Prop) (feasible : ∀ c, ∃ e, good c e)
    (disjoint : ∀ e, ¬ (good false e ∧ good true e)) :
    (∃ p : Policy E, (∀ c, good c (p.run outer price c).2) ∧ worst outer price p = price cheap) ∧
    (∀ p : Policy E, (∀ c, good c (p.run outer price c).2) → price cheap ≤ worst outer price p) := by
  obtain ⟨e₀, h₀⟩ := feasible false
  obtain ⟨e₁, h₁⟩ := feasible true
  let p : Policy E := .read cheap fun b =>
    if b = answer outer false cheap then .stop e₀ else .stop e₁
  have sep := (read_separates outer cheap).symm
  have run₀ : p.run outer price false = (price cheap, e₀) := by simp [p, Policy.run]
  have run₁ : p.run outer price true = (price cheap, e₁) := by simp [p, Policy.run, sep]
  constructor
  · refine ⟨p, ?_, by simp [worst, run₀, run₁]⟩
    intro c
    cases c
    · simpa [run₀] using h₀
    · simpa [run₁] using h₁
  · intro policy valid
    cases policy with
    | stop e => exact False.elim (disjoint e ⟨valid false, valid true⟩)
    | read i next =>
      have h := least i
      simp only [worst, Policy.run]
      omega

end LGGR.ChordSquare
