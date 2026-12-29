import Aleph.«1.2.0.0.10.BoundaryReceipt»
import Aleph.«0.0.2.5.0.UnnamedStructure»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/OmegaHandoff.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! Typed OmegaOne handoff checks. The packet contains natural-number names.
Their interpretation on an intended carrier is a separate term. -/
namespace WitnessedDifference.OmegaHandoff

open BoundaryReceipt (receive markBytes)
open Aleph.Unpointed (PairLabel SamePair UnorderedOccurrence Ends)

structure Sheet where
  scope : Nat
  frame : List UInt8
  edge : Option (Nat × Nat) := none
  roster : Option (List Nat) := none
  deriving Repr

inductive Claim where
  | mark | edge | whole
  deriving Repr

def Matches (p q : Nat × Nat) : Prop :=
  (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)

instance (p q : Nat × Nat) : Decidable (Matches p q) := by unfold Matches; infer_instance

def ExactRoster (p : Nat × Nat) (rows : List Nat) : Prop :=
  p.1 ∈ rows ∧ p.2 ∈ rows ∧ ∀ k ∈ rows, k = p.1 ∨ k = p.2

instance (p : Nat × Nat) (rows : List Nat) : Decidable (ExactRoster p rows) := by
  unfold ExactRoster
  infer_instance

def MarkTerms (l r : Sheet) : Prop :=
  receive l.frame = some .mark ∧ receive r.frame = some .mark ∧ l.scope = r.scope

instance (l r : Sheet) : Decidable (MarkTerms l r) := by unfold MarkTerms; infer_instance

private def edgesOK (l r : Sheet) : Bool :=
  match l.edge, r.edge with
  | some p, some q => decide (p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ Matches p q)
  | _, _ => false

private def rosterOK (s : Sheet) : Bool :=
  match s.edge, s.roster with
  | some p, some rows => decide (ExactRoster p rows)
  | _, _ => false

def accepts (claim : Claim) (l r : Sheet) : Bool :=
  decide (MarkTerms l r) && (match claim with
    | .mark => true
    | .edge => edgesOK l r
    | .whole => edgesOK l r && rosterOK l && rosterOK r)

theorem mark_iff (l r : Sheet) :
    accepts .mark l r = true ↔ l.frame = markBytes ∧ r.frame = markBytes ∧ l.scope = r.scope := by
  simp [accepts, MarkTerms, BoundaryReceipt.receive_exact]

theorem edge_iff (l r : Sheet) :
    accepts .edge l r = true ↔ MarkTerms l r ∧ ∃ p q,
      l.edge = some p ∧ r.edge = some q ∧ p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ Matches p q := by
  cases a : l.edge <;> cases b : r.edge <;> simp [accepts, edgesOK, a, b]

theorem whole_iff (l r : Sheet) {ls rs : List Nat}
    (hl : l.roster = some ls) (hr : r.roster = some rs) :
    accepts .whole l r = true ↔ MarkTerms l r ∧ ∃ p q,
      l.edge = some p ∧ r.edge = some q ∧ p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ Matches p q ∧
        ExactRoster p ls ∧ ExactRoster q rs := by
  cases a : l.edge <;> cases b : r.edge <;> simp [accepts, edgesOK, rosterOK, hl, hr, a, b, and_assoc]

private theorem matches_symm {p q : Nat × Nat} (h : Matches p q) : Matches q p := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨ha.symm,hb.symm⟩
  · exact Or.inr ⟨hb.symm,ha.symm⟩

private theorem mark_swap (l r : Sheet) : MarkTerms l r ↔ MarkTerms r l :=
  ⟨fun ⟨a,b,h⟩ => ⟨b,a,h.symm⟩,fun ⟨b,a,h⟩ => ⟨a,b,h.symm⟩⟩

private theorem edges_swap (l r : Sheet) : edgesOK l r = edgesOK r l := by
  cases a : l.edge <;> cases b : r.edge <;> simp only [edgesOK, a, b] <;> try rfl
  apply decide_eq_decide.mpr
  exact ⟨fun ⟨d,e,h⟩ => ⟨e,d,matches_symm h⟩,fun ⟨e,d,h⟩ => ⟨d,e,matches_symm h⟩⟩

theorem sheets_swap (claim : Claim) (l r : Sheet) : accepts claim l r = accepts claim r l := by
  cases claim <;> simp only [accepts, propext (mark_swap l r), edges_swap l r]
  ac_rfl

def reverseEdge (s : Sheet) : Sheet := {s with edge := s.edge.map Prod.swap}

private theorem roster_reverse (p : Nat × Nat) (xs : List Nat) :
    ExactRoster p.swap xs ↔ ExactRoster p xs :=
  ⟨fun ⟨b,a,k⟩ => ⟨a,b, fun x hx => (k x hx).symm⟩,
   fun ⟨a,b,k⟩ => ⟨b,a, fun x hx => (k x hx).symm⟩⟩

private theorem matches_reverse (p q : Nat × Nat) : Matches p.swap q ↔ Matches p q :=
  ⟨fun h => h.elim (fun a => Or.inr a.symm) (fun a => Or.inl a.symm),
   fun h => h.elim (fun a => Or.inr a.symm) (fun a => Or.inl a.symm)⟩

private theorem reversed_edges (l r : Sheet) : edgesOK (reverseEdge l) r = edgesOK l r := by
  cases a : l.edge <;> cases b : r.edge <;>
    simp [edgesOK, reverseEdge, a, b, matches_reverse, ne_comm]

private theorem reversed_roster (s : Sheet) : rosterOK (reverseEdge s) = rosterOK s := by
  cases a : s.edge <;> cases b : s.roster <;>
    simp [rosterOK, reverseEdge, a, b, roster_reverse]

theorem endpoint_swap (claim : Claim) (l r : Sheet) :
    accepts claim (reverseEdge l) r = accepts claim l r := by
  have mark : decide (MarkTerms (reverseEdge l) r) = decide (MarkTerms l r) := rfl
  cases claim <;> simp only [accepts, mark, reversed_edges, reversed_roster]

abbrev Name (rows : List Nat) := {k : Nat // k ∈ rows}

/-- Coverage and faithfulness are independent terms between each roster and X.
Duplicate rows denote the same offered name. -/
structure Interpretation (rows : List Nat) (X : Type) where
  read : Name rows → X
  total : Function.Surjective read
  faithful : Function.Injective read

/-- Which occupant an offered endpoint denotes on this sheet. -/
def Names (I : Interpretation rows X) (k : Nat) (x : X) : Prop :=
  ∃ i, i.val = k ∧ I.read i = x

def Presents (s : Sheet) (I : Interpretation rows X) (label : PairLabel X) : Prop :=
  ∃ p, s.edge = some p ∧ Names I p.1 label.a ∧ Names I p.2 label.b

/-- Agreement of the two independent readings at shared names. -/
def BindingsAgree (I : Interpretation ls X) (J : Interpretation rs X) : Prop :=
  ∀ k (l : k ∈ ls) (r : k ∈ rs), I.read ⟨k,l⟩ = J.read ⟨k,r⟩

theorem shared_name_sound {I : Interpretation ls X} {J : Interpretation rs X}
    (agree : BindingsAgree I J) {k : Nat} {x y : X}
    (left : Names I k x) (right : Names J k y) : x = y := by
  obtain ⟨⟨i,hi⟩,rfl,rfl⟩ := left
  obtain ⟨⟨j,hj⟩,eq,rfl⟩ := right
  cases eq
  exact agree i hi hj

private def rosterLabel (p : Nat × Nat) (two : p.1 ≠ p.2) (ok : ExactRoster p rows)
    (I : Interpretation rows X) : PairLabel X where
  a := I.read ⟨p.1, ok.1⟩
  b := I.read ⟨p.2, ok.2.1⟩
  distinct := fun h => two (congrArg Subtype.val (I.faithful h))
  covers := fun x => by
    obtain ⟨i,rfl⟩ := I.total x
    exact (ok.2.2 i i.property).imp (fun a => congrArg I.read (Subtype.ext a))
      (fun b => congrArg I.read (Subtype.ext b))

private theorem presents_label (p : Nat × Nat) (two : p.1 ≠ p.2) (ok : ExactRoster p rows)
    (I : Interpretation rows X) (offered : s.edge = some p) :
    Presents s I (rosterLabel p two ok I) :=
  ⟨p,offered,⟨⟨_,ok.1⟩,rfl,rfl⟩,⟨⟨_,ok.2.1⟩,rfl,rfl⟩⟩

/-- The output labels are linked to each sheet's offered endpoint IDs. The
identity of unordered occurrences uses the native SamePair relation. -/
theorem whole_sound {l r : Sheet} {ls rs : List Nat}
    (leftRows : l.roster = some ls) (rightRows : r.roster = some rs)
    (accepted : accepts .whole l r = true)
    (I : Interpretation ls X) (J : Interpretation rs X) (agree : BindingsAgree I J) :
    ∃ a b : PairLabel X, Presents l I a ∧ Presents r J b ∧ SamePair a b ∧
      (Quot.mk SamePair a : UnorderedOccurrence X) = Quot.mk SamePair b := by
  obtain ⟨_,p,q,pl,qr,dp,dq,pq,ll,rr⟩ := (whole_iff l r leftRows rightRows).mp accepted
  let a := rosterLabel p dp ll I
  let b := rosterLabel q dq rr J
  have matchName {i j : Nat} (hi : i ∈ ls) (hj : j ∈ rs) (same : i = j) :
      I.read ⟨i,hi⟩ = J.read ⟨j,hj⟩ := by
    subst j
    exact agree i hi hj
  have pair : SamePair a b := by
    rcases pq with ⟨ab,cd⟩ | ⟨ad,cb⟩
    · exact Or.inl ⟨matchName _ _ ab, matchName _ _ cd⟩
    · exact Or.inr ⟨matchName _ _ ad, matchName _ _ cb⟩
  exact ⟨a,b,presents_label _ _ _ _ pl,presents_label _ _ _ _ qr,pair,Quot.sound pair⟩

theorem whole_supports_ends [DecidableEq X] {l r : Sheet} {ls rs : List Nat}
    (leftRows : l.roster = some ls) (rightRows : r.roster = some rs)
    (accepted : accepts .whole l r = true)
    (I : Interpretation ls X) (J : Interpretation rs X) (agree : BindingsAgree I J) :
    Nonempty (Ends X) := by
  obtain ⟨a,_,_⟩ := whole_sound leftRows rightRows accepted I J agree
  exact ⟨Ends.ofLabel a⟩

/-- An independently faithful binding can be extended by an unseen occupant
without changing the frame, scope, edge, roster or any old equality test. -/
theorem hidden_extension {A X : Type} (f : A → X) (faithful : Function.Injective f) :
    Function.Injective (fun k => some (f k)) ∧ ¬ Function.Surjective (fun k => some (f k)) := by
  refine ⟨fun _ _ h => faithful (Option.some.inj h), ?_⟩
  intro total
  obtain ⟨_,bad⟩ := total none
  cases bad

/-- Totality alone allows two distinct names to collapse to one occupant. -/
theorem collapsed_names :
    Function.Surjective (fun _ : Name [0,1] => ()) ∧
    ¬ Function.Injective (fun _ : Name [0,1] => ()) := by
  refine ⟨fun _ => ⟨⟨0, by decide⟩,rfl⟩, ?_⟩
  intro faithful
  have same := @faithful ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have wrong : (0 : Nat) = 1 := congrArg Subtype.val same
  contradiction

def sample (scope : Nat) : Sheet := ⟨scope,markBytes,some (0,1),some [0,1]⟩

theorem swapped_sample (scope : Nat) : accepts .whole (sample scope) (reverseEdge (sample scope)) = true := by
  apply (whole_iff _ _ rfl rfl).mpr
  refine ⟨⟨rfl,rfl,rfl⟩,(0,1),(1,0),rfl,rfl,by decide,by decide,Or.inr ⟨rfl,rfl⟩,?_,?_⟩ <;> decide

/-- Even the two complete offered sheets cannot distinguish the intended
two-name carrier from its faithful extension by a third occupant. -/
theorem coverage_unrecoverable (scope : Nat) :
    ¬ ∃ classify : Sheet → Sheet → Bool, ∀ (X : Type) (read : Name [0,1] → X),
      Function.Injective read →
      (classify (sample scope) (reverseEdge (sample scope)) = true ↔ Function.Surjective read) := by
  rintro ⟨classify,exactly⟩
  have ok := (exactly (Name [0,1]) id (fun _ _ h => h)).mpr (fun x => ⟨x,rfl⟩)
  have ext := hidden_extension (id : Name [0,1] → Name [0,1]) (fun _ _ h => h)
  exact ext.2 ((exactly _ _ ext.1).mp ok)

#print axioms mark_iff
#print axioms edge_iff
#print axioms whole_iff
#print axioms sheets_swap
#print axioms endpoint_swap
#print axioms shared_name_sound
#print axioms whole_sound
#print axioms whole_supports_ends
#print axioms hidden_extension
#print axioms collapsed_names
#print axioms swapped_sample
#print axioms coverage_unrecoverable

/-! Independent reconstruction of Fugu's proposed local observation. The
propositional implication consumes no equality decision on the carrier. -/
namespace LocalOccurrence

/-- A framing signal recording arrival and byte count forgets even the
distinction between <> and ><. The exact receiver supplies a stronger event. -/
theorem length_cannot_recognize_mark :
    ¬ ∃ judge : Nat → Bool, ∀ frame : List UInt8,
      judge frame.length = (BoundaryReceipt.receive frame).isSome := by
  rintro ⟨judge, test⟩
  have yes : judge 2 = true := test [60, 62]
  have no : judge 2 = false := test [62, 60]
  cases yes.symm.trans no

def Occ {X : Type} (R : X → X → Prop) : Prop := ∃ x y, x ≠ y ∧ R x y

def swapEdge (u : Aleph.Unpointed.Unpointed) (x y : u.H) : Prop :=
  y = u.ends.swap x ∨ x = u.ends.swap y

theorem swapEdge_symmetric (u : Aleph.Unpointed.Unpointed) (x y : u.H) :
    swapEdge u x y → swapEdge u y x := Or.symm

theorem of_unpointed (u : Aleph.Unpointed.Unpointed) : Occ (swapEdge u) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  exact ⟨a, u.ends.swap a, (u.ends.free a).symm, Or.inl rfl⟩

/-- For the symmetric graph of any operation the exact cost of a local
occurrence is one moved input. The other inputs may even be fixed. -/
theorem graph_occ_iff_moved {X : Type} (step : X → X) :
    Occ (fun x y => y = step x ∨ x = step y) ↔ ∃ x, step x ≠ x := by
  constructor
  · rintro ⟨x, y, distinct, h | h⟩
    · exact ⟨x, fun fixed => distinct (h.trans fixed).symm⟩
    · exact ⟨y, fun fixed => distinct (h.trans fixed)⟩
  · rintro ⟨x, moved⟩
    exact ⟨x, step x, moved.symm, Or.inl rfl⟩

/-- The relation is undirected. Adding a third possible occupant leaves
the edge visible and makes any Unpointed expansion on that carrier impossible. -/
def oneEdge (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

theorem three_point_obstruction :
    (∀ x y, oneEdge x y → oneEdge y x) ∧ Occ oneEdge ∧ ¬ Nonempty (Aleph.Unpointed.Ends (Fin 3)) := by
  refine ⟨?_, ⟨0, 1, by decide, Or.inl ⟨rfl,rfl⟩⟩, ?_⟩
  · intro x y edge
    rcases edge with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩
  · rintro ⟨ends⟩
    obtain ⟨a, covers⟩ := ends.oneOrbit
    have three : ∀ a b : Fin 3, ¬ (∀ x, x = a ∨ x = b) := by decide
    exact three a (ends.swap a) covers

/-- A decidable certificate test has more inputs than the statement it
establishes. Its two input names disappear in the propositional result. -/
theorem checked_pair {X : Type} [DecidableEq X] (R : X → X → Prop)
    [DecidableRel R] (x y : X) (accept : decide (x ≠ y ∧ R x y) = true) : Occ R :=
  ⟨x, y, of_decide_eq_true accept⟩

#print axioms length_cannot_recognize_mark
#print axioms swapEdge_symmetric
#print axioms of_unpointed
#print axioms graph_occ_iff_moved
#print axioms three_point_obstruction
#print axioms checked_pair

end LocalOccurrence
end WitnessedDifference.OmegaHandoff
