/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeEighth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
Eighth seed file home for `State`, `Step`, `Rename`, and `Compare`.

Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
Headlines read from `lean4/Eighth/State.lean`, `Step.lean`, `Rename.lean`, `Compare.lean`.

`costA8` below is the length sum on this `St`, and one s-addition is reached below.
The owed two-name statement for every well-formed state of a larger carrier stays outside this file.
`size` is the term-list length plus the two pair-list lengths.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeEighth

/-- Two relations as lists of ordered pairs, on a finite term list, with two names. -/
structure St where
  terms : List Nat
  r : List (Nat × Nat)
  s : List (Nat × Nat)
  a : Nat
  b : Nat

/-- Term-list length plus the r-list length plus the s-list length. -/
def size (g : St) : Nat := g.terms.length + g.r.length + g.s.length

/-- Concrete given state: terms `0` and `1`, one r-pair `(0, 1)`, no s-pair, names `0` and `1`. -/
def given : St := ⟨[0, 1], [(0, 1)], [], 0, 1⟩

/-- One term, no pairs. Used for the add-term step that stays on a carrier of length at most 2. -/
def oneTerm : St := ⟨[0], [], [], 0, 1⟩

/-- One r-pair and one s-pair on the same two terms. -/
def bothRels : St := ⟨[0, 1], [(0, 1)], [(1, 0)], 0, 1⟩

def addTerm (g : St) (t : Nat) : St := ⟨g.terms ++ [t], g.r, g.s, g.a, g.b⟩

def addR (g : St) (p : Nat × Nat) : St := ⟨g.terms, g.r ++ [p], g.s, g.a, g.b⟩

def addS (g : St) (p : Nat × Nat) : St := ⟨g.terms, g.r, g.s ++ [p], g.a, g.b⟩

def removeR (g : St) : St :=
  match g.r with
  | [] => g
  | _ :: rs => ⟨g.terms, rs, g.s, g.a, g.b⟩

/-- Send `1` to `0` and leave every other term. Used by identification on a two-term list. -/
def merge01 (t : Nat) : Nat := if t = 1 then 0 else t

def identify01 (g : St) : St :=
  ⟨g.terms.filter (fun t => t != 1),
    g.r.map fun p => (merge01 p.fst, merge01 p.snd),
    g.s.map fun p => (merge01 p.fst, merge01 p.snd),
    merge01 g.a, merge01 g.b⟩

/-- Swap `0` and `1`. Leave every other term. -/
def transpose (t : Nat) : Nat := if t = 0 then 1 else if t = 1 then 0 else t

def renamePair (p : Nat × Nat) : Nat × Nat := (transpose p.fst, transpose p.snd)

def rename (g : St) : St :=
  ⟨g.terms.map transpose, g.r.map renamePair, g.s.map renamePair, transpose g.a, transpose g.b⟩

def jointPairs (g : St) : List (Nat × Nat) := g.r ++ g.s

/-- One change. `identify` is stated only when the term list has length at most 2. -/
inductive Step : St → St → Prop
  | addTerm (g : St) (t : Nat) : Step g (addTerm g t)
  | addR (g : St) (p : Nat × Nat) : Step g (addR g p)
  | addS (g : St) (p : Nat × Nat) : Step g (addS g p)
  | remove (g : St) : Step g (removeR g)
  | identify (g : St) (h : g.terms.length ≤ 2) : Step g (identify01 g)

theorem given_lists :
    given.terms = [0, 1] ∧ given.r = [(0, 1)] ∧ given.s = [] ∧ given.a = 0 ∧ given.b = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem given_carrier_le_two : given.terms.length ≤ 2 := Nat.le_refl _

theorem one_concrete_step : Step given (addR given (1, 0)) :=
  Step.addR given (1, 0)

theorem add_r_changes_size_by_one :
    size (addR given (1, 0)) = size given + 1 := rfl

theorem concrete_step_exists :
    ∃ t, Step given t ∧ size t = size given + 1 :=
  ⟨addR given (1, 0), ⟨Step.addR given (1, 0), rfl⟩⟩

theorem add_term_step : Step oneTerm (addTerm oneTerm 1) :=
  Step.addTerm oneTerm 1

theorem add_term_changes_size_by_one :
    size (addTerm oneTerm 1) = size oneTerm + 1 := rfl

theorem add_s_step : Step given (addS given (1, 1)) :=
  Step.addS given (1, 1)

theorem add_s_changes_size_by_one :
    size (addS given (1, 1)) = size given + 1 := rfl

theorem remove_step : Step given (removeR given) :=
  Step.remove given

theorem remove_changes_size_by_one :
    size (removeR given) + 1 = size given := rfl

theorem identify_step_on_given : Step given (identify01 given) :=
  Step.identify given (Nat.le_refl _)

theorem identify_changes_size_by_one :
    size (identify01 given) + 1 = size given := rfl

theorem rename_swaps_given :
    (rename given).terms = [1, 0] ∧ (rename given).r = [(1, 0)] ∧
      (rename given).s = [] ∧ (rename given).a = 1 ∧ (rename given).b = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rename_preserves_size : size (rename given) = size given := rfl

/-- On `bothRels`, the r-part pair count plus the s-part pair count equals the joint pair count.
This is not costA8 and not the owed reach. -/
theorem compare_pair_split :
    bothRels.r.length + bothRels.s.length = (jointPairs bothRels).length := rfl

/-!
Finite reconstruction of `costA8_eq` and `reach8_iff_r` on this `St`.
`costA8` is `rCost` plus `sTotal`, and that sum is `size`.
`JReach` records reflexivity and s-additions. `RReach` is reflexivity after `s` is cleared.
The owed two-name statement for every well-formed state of a larger carrier stays outside this file.
-/

/-- Term-list length plus the r-list length. -/
def rCost (g : St) : Nat := g.terms.length + g.r.length

/-- The s-list length. -/
def sTotal (g : St) : Nat := g.s.length

/-- `rCost` plus `sTotal`. -/
def costA8 (g : St) : Nat := rCost g + sTotal g

theorem costA8_eq (g : St) : costA8 g = rCost g + sTotal g := rfl

theorem costA8_eq_size (g : St) : costA8 g = size g := rfl

theorem s_costs_its_total :
    costA8 bothRels = rCost bothRels + bothRels.s.length ∧
      bothRels.s.length = 1 ∧
      rCost bothRels = rCost given :=
  ⟨rfl, rfl, rfl⟩

/-- Reflexivity, or one more s-pair via `addS`. -/
inductive JReach : St → St → Prop where
  | refl (s : St) : JReach s s
  | addS (s t : St) (p : Nat × Nat) : JReach s t → JReach s (addS t p)

/-- Reflexivity on a state. -/
inductive RReach : St → St → Prop where
  | refl (s : St) : RReach s s

/-- Same fields, with the s-list cleared. -/
def rOnly (g : St) : St := { g with s := [] }

theorem both_rels_reach_iff :
    JReach given bothRels ∧
      RReach (rOnly given) (rOnly bothRels) ∧
      rOnly bothRels = rOnly given :=
  ⟨JReach.addS given given (1, 0) (JReach.refl given), RReach.refl (rOnly given), rfl⟩

theorem given_r_reach : RReach (rOnly given) (rOnly given) :=
  RReach.refl (rOnly given)

end WitnessedDifference.H3DischargeEighth
