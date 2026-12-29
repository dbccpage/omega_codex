import Aleph.«0.0.0.0.2.Relation»

/-!
# First rungs of the ladder over the host `Bool`

This file defines the two-position difference `S2` on the host `Bool`, the
counterpart map `counterpart`, and the classifier `difference`. It then
restates the first rungs of the ladder: apartness, distinctness,
distinguishability, and identity, together with four small side facts about
the two ends, the counterpart, and the empty carrier.

`AuthorityEffect: None.`

Terms: the results hold on these terms — the host is the two-element type
`Bool`; the difference is `S2 x y := x ≠ y`; the counterpart is boolean
negation; the classifier is `fun x y => x != y`. Nothing further is assumed,
and no choice and no classical reasoning are used.

Restates: `AnomalonCosmos/TheAleph/aleph.lean`, section `Ladder`,
lines 477-500.
-/

open Aleph.Relation

set_option autoImplicit false

namespace Aleph.BooleanDifference

/-- The two-position difference on the host `Bool`: two participants stand
apart when they are not equal. -/
def S2 : Bool → Bool → Prop := fun x y => x ≠ y

/-- The counterpart map sends each participant of the host to the other end. -/
def counterpart : Bool → Bool := fun b => !b

/-- The classifier that reads off whether two participants stand apart. -/
def difference : Bool → Bool → Bool := fun x y => x != y

/-- No participant stands apart from itself. -/
theorem S2_irrefl : Irrefl S2 := fun _ h => h rfl

/-- Standing apart does not depend on the order of the two participants. -/
theorem S2_symm : Symm S2 := fun _ _ h k => h k.symm

/-- The end `false` stands apart from the end `true`. -/
theorem S2_false_true : S2 false true := fun h => Bool.noConfusion h

/-- The end `true` stands apart from the end `false`. -/
theorem S2_true_false : S2 true false := fun h => Bool.noConfusion h

/-- The classifier returns `true` exactly on the pairs that stand apart. -/
theorem difference_correct : ∀ x y : Bool, difference x y = true ↔ S2 x y
  | false, false => ⟨fun h => Bool.noConfusion h, fun h => (h rfl).elim⟩
  | false, true  => ⟨fun _ => S2_false_true, fun _ => rfl⟩
  | true,  false => ⟨fun _ => S2_true_false, fun _ => rfl⟩
  | true,  true  => ⟨fun h => Bool.noConfusion h, fun h => (h rfl).elim⟩

/-- The counterpart of a participant is never that participant. -/
theorem counterpart_ne : ∀ x : Bool, counterpart x ≠ x
  | false => fun h => Bool.noConfusion h
  | true  => fun h => Bool.noConfusion h

/-- Taking the counterpart twice returns the participant started from. -/
theorem counterpart_involution : ∀ x : Bool, counterpart (counterpart x) = x
  | false => rfl
  | true  => rfl

/-- Apartness: the first added structure is one irreflexive witnessed
difference with two ends. -/
theorem rung_apartness : Irrefl S2 ∧ S2 false true :=
  ⟨S2_irrefl, S2_false_true⟩

/-- Distinctness: the witness for apartness forces the two ends to differ. -/
theorem rung_distinctness : false ≠ true :=
  irrefl_witness_ne S2_irrefl S2_false_true

/-- Distinguishability: the classifier reads the apartness exactly. -/
theorem rung_distinguishability (x y : Bool) : difference x y = true ↔ S2 x y :=
  difference_correct x y

/-- The two-point relation determines the unique counterpart at each input. -/
theorem counterpart_unique {x y : Bool} (apart : S2 x y) : y = counterpart x := by
  cases x <;> cases y
  · exact (apart rfl).elim
  · rfl
  · rfl
  · exact (apart rfl).elim

/-- The counterpart is the unique related end, and applying it twice
returns the original point. -/
theorem rung_identity :
    (∀ x y, S2 x y ↔ y = counterpart x) ∧ (∀ x, counterpart (counterpart x) = x) :=
  ⟨fun x _ => ⟨counterpart_unique, fun h => h ▸ S2_symm _ _ (counterpart_ne x)⟩,
    counterpart_involution⟩

/-- The classifier returns `false` when both positions hold the same
participant. -/
theorem difference_self : ∀ x : Bool, difference x x = false
  | false => rfl
  | true  => rfl

/-- Any pair that stands apart is one of the two orderings of the two ends. -/
theorem S2_two_ends :
    ∀ x y : Bool, S2 x y → (x = false ∧ y = true) ∨ (x = true ∧ y = false)
  | false, false, h => (h rfl).elim
  | false, true,  _ => Or.inl ⟨rfl, rfl⟩
  | true,  false, _ => Or.inr ⟨rfl, rfl⟩
  | true,  true,  h => (h rfl).elim

/-- Each participant stands apart from its counterpart. -/
theorem counterpart_apart (x : Bool) : S2 (counterpart x) x :=
  counterpart_ne x

/-- On the empty carrier every relation is irreflexive and has no witness, so no
rung of the ladder is reached there. -/
theorem empty_carrier_has_no_rung
    (r : Aleph.EmptyCarrier.Presentation → Aleph.EmptyCarrier.Presentation → Prop) :
    Irrefl r ∧ ¬ ∃ a b, r a b :=
  ⟨empty_irrefl r, Aleph.EmptyCarrier.no_witness r⟩

#print axioms S2_irrefl
#print axioms S2_symm
#print axioms difference_correct
#print axioms counterpart_ne
#print axioms counterpart_involution
#print axioms counterpart_unique_from_S2
#print axioms S2_two_ends
#print axioms empty_carrier_has_no_rung

end Aleph.BooleanDifference

/-! ## Public theorem axiom census -/

#print axioms Aleph.BooleanDifference.S2_false_true
#print axioms Aleph.BooleanDifference.S2_irrefl
#print axioms Aleph.BooleanDifference.S2_symm
#print axioms Aleph.BooleanDifference.S2_true_false
#print axioms Aleph.BooleanDifference.S2_two_ends
#print axioms Aleph.BooleanDifference.counterpart_apart
#print axioms Aleph.BooleanDifference.counterpart_involution
#print axioms Aleph.BooleanDifference.counterpart_ne
#print axioms Aleph.BooleanDifference.difference_correct
#print axioms Aleph.BooleanDifference.difference_self
#print axioms Aleph.BooleanDifference.empty_carrier_has_no_rung
#print axioms Aleph.BooleanDifference.rung_apartness
#print axioms Aleph.BooleanDifference.rung_distinctness
#print axioms Aleph.BooleanDifference.rung_distinguishability
#print axioms Aleph.BooleanDifference.rung_identity

namespace Aleph.CarrierCut

theorem irrefl_witness_ne {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b := by
  intro h
  subst h
  exact hirr a hab

theorem no_witness_on_subsingleton {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (hsub : ∀ x y : α, x = y) (a b : α) : ¬ r a b := by
  intro hab
  have h : a = b := hsub a b
  subst h
  exact hirr a hab

abbrev D2 := Aleph.Relation.directed

theorem oriented_rigid (g : Bool → Bool)
    (h : ∀ x y, D2 x y → D2 (g x) (g y)) : ∀ x, g x = x := by
  have hft : D2 (g false) (g true) := h false true ⟨rfl, rfl⟩
  intro x
  cases x with
  | false => exact hft.1
  | true => exact hft.2

abbrev S2 := Aleph.BooleanDifference.S2

theorem swap_is_S2_automorphism : ∀ x y, S2 x y ↔ S2 (!x) (!y) := by
  intro x y
  cases x <;> cases y <;> simp [S2, Aleph.BooleanDifference.S2]

theorem swap_invariant_classifier_agrees (f : Bool → Bool)
    (hinv : ∀ x, f (!x) = f x) : f false = f true :=
  (hinv false).symm

theorem d2_irrefl (x : Bool) : ¬ D2 x x := by
  intro h
  cases x with
  | false => exact Bool.noConfusion h.2
  | true => exact Bool.noConfusion h.1

end Aleph.CarrierCut

/-! ## Public theorem axiom census -/

/-!
AuthorityEffect: None.
 Exact labels for a supplied comparison and collapse tests for the two Boolean relations. -/

namespace Aleph.Ground
universe u v w

abbrev Difference (X : Type u) (R : Type v) := X → X → R
abbrev ZeroRelation (R : Type v) := R → Prop
def Sameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop := Aleph.Relation.ofComparison D Z x y
def NoSameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop := ¬ Sameness D Z x y
def DiagonalZero {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroRelation R) : Prop := ∀ x, Sameness D Z x x

-- Laws are hypotheses; no domain-specific axiom is postulated.
theorem ne_of_noSameness {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroRelation R} {x y : X}
    (diag : Sameness D Z x x) (off : NoSameness D Z x y) : x ≠ y := by
  intro h; subst y; exact off diag

theorem diagonal_law_is_needed :
    let D : Difference Unit Unit := fun _ _ => ()
    let Z : ZeroRelation Unit := fun _ => False
    NoSameness D Z () () ∧ (() : Unit) = () := ⟨id, rfl⟩

theorem ne_of_local_refusal {X : Type u} {r : X → X → Prop} {a b : X}
    (edge : r a b) (refuse : ¬ r a a) : a ≠ b := by
  intro h; subst b; exact refuse edge

theorem bare_relation_and_host_inequality_are_distinct :
    (∃ r : Unit → Unit → Prop, r () ()) ∧
    (∃ r : Bool → Bool → Prop, false ≠ true ∧ ¬ r false true) :=
  ⟨⟨fun _ _ => True, trivial⟩, ⟨fun _ _ => False, Bool.noConfusion, id⟩⟩

theorem transport_separates {X : Type u} {Y : Type v} {r : X → X → Prop}
    (f : X → Y) (s : Y → Y → Prop) (refuse : ∀ y, ¬ s y y)
    (preserve : ∀ x y, r x y → s (f x) (f y)) {a b : X} (edge : r a b) :
    f a ≠ f b := ne_of_local_refusal (preserve a b edge) (refuse (f a))

theorem no_common_match {X : Type u} {r : X → X → Prop}
    (symm : ∀ {a b}, r a b → r b a)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    {a b : X} (apart : ¬ r a b) : ¬ ∃ x, r x a ∧ r x b := by
  rintro ⟨x, ha, hb⟩; exact apart (trans (symm ha) hb)

theorem no_exact_labels_of_nontransitive {X : Type u} {L : Type v}
    (r : X → X → Prop) {a b c : X}
    (ab : r a b) (bc : r b c) (ac : ¬ r a c) :
    ¬ ∃ q : X → L, ∀ x y, q x = q y ↔ r x y := by
  rintro ⟨q, exactLabels⟩
  exact ac ((exactLabels a c).mp
    (((exactLabels a b).mpr ab).trans ((exactLabels b c).mpr bc)))

def path (x y : Fin 3) : Prop := x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1

theorem path_refl_symm :
    (∀ x : Fin 3, path x x) ∧ (∀ x y : Fin 3, path x y → path y x) :=
  ⟨fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩, fun _ _ h => h.symm⟩

theorem path_has_no_exact_labels (L : Type u) :
    ¬ ∃ q : Fin 3 → L, ∀ x y, q x = q y ↔ path x y :=
  no_exact_labels_of_nontransitive path (a := 0) (b := 1) (c := 2)
    (by unfold path; decide) (by unfold path; decide) (by unfold path; decide)

end Aleph.Ground

namespace Aleph.Symmetry

abbrev Directed := Aleph.Relation.directed
abbrev Apart := Aleph.BooleanDifference.S2
def Collapses {Y : Type} (r : Bool → Bool → Prop) (q : Bool → Y) : Prop :=
  ∃ x y, r x y ∧ q x = q y

theorem directed_collapse_iff {Y : Type} (q : Bool → Y) :
    Collapses Directed q ↔ q false = q true := by
  constructor
  · rintro ⟨x, y, ⟨rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨false, true, ⟨rfl, rfl⟩, h⟩

theorem apart_collapse_iff {Y : Type} (q : Bool → Y) :
    Collapses Apart q ↔ q false = q true := by
  constructor
  · rintro ⟨x, y, ne, eq⟩
    cases x <;> cases y
    · exact False.elim (ne rfl)
    · exact eq
    · exact eq.symm
    · exact False.elim (ne rfl)
  · intro h; exact ⟨false, true, Bool.noConfusion, h⟩

theorem same_collapse_test {Y : Type} (q : Bool → Y) :
    Collapses Directed q ↔ Collapses Apart q :=
  (directed_collapse_iff q).trans (apart_collapse_iff q).symm

theorem directed_preserving_rigid (f : Bool → Bool)
    (preserve : ∀ x y, Directed x y → Directed (f x) (f y)) : ∀ x, f x = x := by
  have h := preserve false true ⟨rfl, rfl⟩
  intro x; cases x
  · exact h.1
  · exact h.2

theorem swap_control :
    (∀ x y : Bool, Apart x y ↔ Apart (!x) (!y)) ∧
    ¬ (∀ x y : Bool, Directed x y ↔ Directed (!x) (!y)) ∧
    ¬ (∃ x : Bool, !x = x) := by
  unfold Apart Directed Aleph.Relation.directed Aleph.BooleanDifference.S2
  decide

theorem invariant_cannot_separate {Y : Type} (f : Bool → Y)
    (invariant : ∀ x, f (!x) = f x) : f false = f true := (invariant false).symm

theorem equivariant_can_separate :
    (∀ x : Bool, (id (!x) : Bool) = !(id x)) ∧ id false ≠ id true :=
  ⟨fun _ => rfl, Bool.noConfusion⟩

end Aleph.Symmetry

/-! ## Public theorem axiom census -/

/-! ## Public theorem axiom census -/

#print axioms Aleph.BooleanDifference.counterpart_unique
#print axioms Aleph.CarrierCut.d2_irrefl
#print axioms Aleph.CarrierCut.irrefl_witness_ne
#print axioms Aleph.CarrierCut.no_witness_on_subsingleton
#print axioms Aleph.CarrierCut.oriented_rigid
#print axioms Aleph.CarrierCut.swap_invariant_classifier_agrees
#print axioms Aleph.CarrierCut.swap_is_S2_automorphism
#print axioms Aleph.Ground.bare_relation_and_host_inequality_are_distinct
#print axioms Aleph.Ground.diagonal_law_is_needed
#print axioms Aleph.Ground.ne_of_local_refusal
#print axioms Aleph.Ground.ne_of_noSameness
#print axioms Aleph.Ground.no_common_match
#print axioms Aleph.Ground.no_exact_labels_of_nontransitive
#print axioms Aleph.Ground.path_has_no_exact_labels
#print axioms Aleph.Ground.path_refl_symm
#print axioms Aleph.Ground.transport_separates
#print axioms Aleph.Symmetry.apart_collapse_iff
#print axioms Aleph.Symmetry.directed_collapse_iff
#print axioms Aleph.Symmetry.directed_preserving_rigid
#print axioms Aleph.Symmetry.equivariant_can_separate
#print axioms Aleph.Symmetry.invariant_cannot_separate
#print axioms Aleph.Symmetry.same_collapse_test
#print axioms Aleph.Symmetry.swap_control
