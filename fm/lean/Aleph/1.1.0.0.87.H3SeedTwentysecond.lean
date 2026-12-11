/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedTwentysecond.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-second seed: merge, undo, record, and the seventh read-back

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4_core/Twentysecond/Merge.lean`, `lean4_core/Twentysecond/Undo.lean`,
`lean4_core/Twentysecond/Record.lean`, `lean4_core/Twentysecond/Seventh.lean`,
`paper/twentysecond/paper.md`.

Task: a state whose plain part is not a seventh state, and a partner pair that leaves the plain part.
Comparison class: atom lists on which a partner pair cancels, including the spread of width `c`
before one identification, and states whose atoms lie strictly below `n`.
Cost measure: `phi = n + plain length`. On that class, a missing seventh read-back costs at least 2.
The grid-sum identity is not this gap.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedTwentysecond

inductive Rel where
  | r
  | s
  deriving BEq, DecidableEq, Repr

structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving BEq, DecidableEq, Repr

def partner (a : Atom) : Atom :=
  ⟨match a.q with | .r => .s | .s => .r, a.x, a.y⟩

def split : List Atom → List Atom × List Atom
  | [] => ([], [])
  | a :: xs =>
    let tail := split xs
    if tail.1.elem (partner a) then
      (tail.1.erase (partner a), a :: partner a :: tail.2)
    else
      (a :: tail.1, tail.2)

def plain (xs : List Atom) : List Atom := (split xs).1

def together (xs : List Atom) : List Atom := (split xs).2

def loopR : Atom := ⟨.r, 0, 0⟩
def loopS : Atom := ⟨.s, 0, 0⟩

def glue (n u v w : Nat) : Nat :=
  if (if w = v then u else w) = n - 1 then v else if w = v then u else w

def atomGlue (a : Atom) : Atom := ⟨a.q, glue 2 0 1 a.x, glue 2 0 1 a.y⟩

def spread : Nat → List Atom
  | 0 => []
  | c + 1 => ⟨.r, 0, 1⟩ :: ⟨.s, 1, 0⟩ :: spread c

def loops : Nat → List Atom
  | 0 => []
  | c + 1 => loopR :: loopS :: loops c

def readBack : List Atom → Option (List (Nat × Nat))
  | [] => some []
  | ⟨.s, _, _⟩ :: _ => none
  | ⟨.r, x, y⟩ :: xs => (readBack xs).map (fun ps => (x, y) :: ps)

def phi (n : Nat) : List Atom → Nat := fun xs => n + (plain xs).length

def ofR (ps : List (Nat × Nat)) : List Atom :=
  ps.map fun p => ⟨.r, p.1, p.2⟩

theorem glue_zero : glue 2 0 1 0 = 0 := by
  simp [glue]

theorem glue_one : glue 2 0 1 1 = 0 := by
  simp [glue]

theorem merge_loses :
    plain [loopR, loopS] = plain ([] : List Atom) ∧
      [loopR, loopS].length = 2 ∧
      (1 + [loopR, loopS].length) = 3 ∧
      phi 1 [loopR, loopS] = 1 := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · rfl
  · rfl

theorem two_additions_return_iff :
    plain [partner loopR, loopR] = [] ∧ plain [loopR, loopR] = [loopR, loopR] := by
  refine ⟨rfl, rfl⟩

theorem identify_takes : ∀ c, (spread c).map atomGlue = loops c
  | 0 => rfl
  | c + 1 => by
    simp [spread, loops, atomGlue, identify_takes c, glue_zero, glue_one, loopR, loopS]

theorem plain_loops_one : plain (loops 1) = [] ∧ together (loops 1) = loops 1 := by
  refine ⟨rfl, rfl⟩

theorem carried_additions_merge :
    plain (loops 1) = [] ∧ (loops 1).length = 2 ∧ phi 1 (loops 1) = 1 := by
  refine ⟨rfl, rfl, rfl⟩

theorem s_of_none : ∀ xs, readBack xs = none → ∃ a, a ∈ xs ∧ a.q = Rel.s
  | [] => fun h => by simp [readBack] at h
  | ⟨.s, x, y⟩ :: _ => fun _ => ⟨⟨.s, x, y⟩, List.mem_cons_self, rfl⟩
  | ⟨.r, _, _⟩ :: xs => fun h => by
    simp [readBack] at h
    obtain ⟨a, ha, hq⟩ := s_of_none xs h
    exact ⟨a, List.mem_cons_of_mem _ ha, hq⟩

theorem length_ge_one {a : Atom} {xs : List Atom} (h : a ∈ xs) : 1 ≤ xs.length := by
  cases xs with
  | nil => cases h
  | cons _ _ => simp

/-- Task: plain part is not a seventh state. Comparison class: atoms with coordinates below `n`.
Cost measure: `phi = n + plain length`. Bound: at least 2. -/
theorem readBack_none_phi {n : Nat} {xs : List Atom}
    (hall : ∀ a ∈ plain xs, a.x < n ∧ a.y < n)
    (h : readBack (plain xs) = none) : 2 ≤ phi n xs := by
  obtain ⟨a, ha, hq⟩ := s_of_none (plain xs) h
  have hx := (hall a ha).1
  have hlen := length_ge_one ha
  unfold phi
  omega

theorem ofR_same_iff : ∀ ps qs, ofR ps = ofR qs ↔ ps = qs := by
  intro ps qs
  constructor
  · intro h
    induction ps generalizing qs with
    | nil =>
      cases qs with
      | nil => rfl
      | cons _ _ => simp [ofR] at h
    | cons p ps ih =>
      cases qs with
      | nil => simp [ofR] at h
      | cons q qs =>
        simp [ofR] at h
        rcases h with ⟨hp, htail⟩
        cases p with
        | mk px py =>
          cases q with
          | mk qx qy =>
            simp at hp
            rcases hp with ⟨hx, hy⟩
            have : (px, py) = (qx, qy) := Prod.ext hx hy
            rw [this, ih qs htail]
  · intro h
    subst h
    rfl

end WitnessedDifference.H3SeedTwentysecond
