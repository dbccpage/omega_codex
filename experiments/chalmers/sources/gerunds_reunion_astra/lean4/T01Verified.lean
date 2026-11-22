import WitnessedDifference.SequentialRetention

set_option autoImplicit false

namespace T01
open WitnessedDifference.SequentialRetention

inductive Act (P : Type) where
  | naming
  | reading (words : P)

structure Entry (P : Type) where
  act : Act P
  art : Option P

structure Terms (P : Type) where
  S : Type
  entry : S → Entry P

structure Ref {P : Type} (g : Terms P) where
  pos : g.S

variable {P : Type} {G : Terms P}

def empty (P : Type) : Terms P := ⟨Empty, Empty.elim⟩

def push (g : Terms P) (a : Entry P) : Terms P where
  S := Option g.S
  entry := fun
    | none => a
    | some s => g.entry s

def here (g : Terms P) (a : Entry P) : Ref (push g a) := ⟨none⟩
def up (a : Entry P) (r : Ref G) : Ref (push G a) := ⟨some r.pos⟩

def bindAt {H : Type} (env : H → Ref G) (a : Entry P) :
    Option H → Ref (push G a)
  | none => here G a
  | some h => up a (env h)

theorem up_entry (a : Entry P) (r : Ref G) :
    (push G a).entry (up a r).pos = G.entry r.pos := rfl

theorem old_ne_here (a : Entry P) (r : Ref G) : up a r ≠ here G a := by
  intro e
  have h : (some r.pos : Option G.S) = none :=
    congrArg (fun t : Ref (push G a) => t.pos) e
  cases h

def readEntry (p : P) (a : Option P) : Entry P := ⟨.reading p, a⟩

theorem two_readings (g : Terms P) (p : P) (a b : Option P) :
    up (readEntry p b) (here g (readEntry p a)) ≠
      here (push g (readEntry p a)) (readEntry p b) :=
  old_ne_here (readEntry p b) (here g (readEntry p a))

structure Sheet {P : Type} (g : Terms P) where
  link : Option (Ref g)
  body : P

structure Kept {P : Type} (g : Terms P) where
  sheet : Sheet g

structure Delivered {P : Type} (g : Terms P) where
  sheet : Sheet g

def literal (g : Terms P) (p : P) : Sheet g := ⟨none, p⟩
def retain (s : Sheet G) : Kept G := ⟨s⟩
def deliver (k : Kept G) : Delivered G := ⟨k.sheet⟩

def quoteAt (r : Ref G) : Option (Sheet G) :=
  (G.entry r.pos).art.map (fun p => ⟨some r, p⟩)

def ship (r : Ref G) : Option (Delivered G) :=
  (quoteAt r).map (fun s => deliver (retain s))

theorem ship_at (r : Ref G) (p : P) (hp : (G.entry r.pos).art = some p) :
    ship r = some (deliver (retain (⟨some r, p⟩ : Sheet G))) := by
  simp [ship, quoteAt, hp]

theorem source_reference {H J : Type} (env : H → Ref G)
    (f : H → J) (back : J → H) (cancel : ∀ i, back (f i) = i) (i : H) :
    env (back (f i)) = env i ∧
    ∀ p, (G.entry (env i).pos).art = some p →
      ship (env (back (f i))) =
        some (deliver (retain (⟨some (env i), p⟩ : Sheet G))) := by
  refine ⟨congrArg env (cancel i), ?_⟩
  intro p hp
  rw [cancel i]
  exact ship_at (env i) p hp

theorem substitution {I Z L O : Type} [DecidableEq Z] [DecidableEq L]
    (xs : List I) (src : I → Ref G) (a : I → P) (box : I → Delivered G)
    (ha : ∀ x, x ∈ xs → (G.entry (src x).pos).art = some (a x))
    (hs : ∀ x, x ∈ xs → ship (src x) = some (box x))
    (view : P → Z) (later : I → L) (k : Ref G → L → O) :
    (∃ d : Z → L → Option O, ∀ x, x ∈ xs →
      d (view (box x).sheet.body) (later x) = some (k (src x) (later x))) ↔
    Adequate xs a later (fun x => k (src x) (later x)) view := by
  have hb (x : I) (hx : x ∈ xs) : (box x).sheet.body = a x := by
    have he := Option.some.inj
      ((hs x hx).symm.trans (ship_at (src x) (a x) (ha x hx)))
    exact congrArg (fun t : Delivered G => t.sheet.body) he
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h
    apply adequate_of_decoder xs a later (fun x => k (src x) (later x)) view d
    intro x hx
    rw [← hb x hx]
    exact hd x hx
  · intro h
    obtain ⟨d, hd⟩ :=
      (adequate_iff_decoder xs a later (fun x => k (src x) (later x)) view).mp h
    refine ⟨d, ?_⟩
    intro x hx
    rw [hb x hx]
    exact hd x hx

inductive Row where | u | v | twin | turn
inductive Txt where | card | ell | arr
  deriving DecidableEq

def note : Row → Txt
  | .v => .arr
  | .twin => .arr
  | _ => .ell

def mode : Row → Act Txt
  | .u => .naming
  | _ => .reading .card

def cardScope : Terms Txt := ⟨Row, fun i => ⟨mode i, some (note i)⟩⟩
def atRow (i : Row) : Ref cardScope := ⟨i⟩
def inbox (i : Row) : Delivered cardScope :=
  deliver (retain (⟨some (atRow i), note i⟩ : Sheet cardScope))

theorem card_link (i : Row) : ship (atRow i) = some (inbox i) := rfl

def decode : Txt → Bool → Option Bool
  | .card, _ => none
  | .ell, b => some b
  | .arr, b => some (!b)

def nextFlag : Row → Bool → Bool
  | .v, b => !b
  | .twin, b => !b
  | _, b => b

theorem card_preserves (i : Row) (b : Bool) :
    decode (inbox i).sheet.body b = some (nextFlag i b) := by
  cases i <;> cases b <;> rfl

def atV : Row → Bool
  | .v => true
  | _ => false

theorem card_fails :
    ¬ ∃ d : Txt → Bool → Option Bool, ∀ i b,
      d (inbox i).sheet.body b = some (atV i) := by
  intro h
  obtain ⟨d, hd⟩ := h
  have e : (some true : Option Bool) = some false :=
    (hd .v true).symm.trans (hd .twin true)
  have bad : true = false := Option.some.inj e
  cases bad

#print axioms up_entry
#print axioms old_ne_here
#print axioms two_readings
#print axioms ship_at
#print axioms source_reference
#print axioms substitution
#print axioms card_link
#print axioms card_preserves
#print axioms card_fails

end T01
