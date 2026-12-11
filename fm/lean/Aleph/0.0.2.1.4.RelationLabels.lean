import Aleph.«0.0.1.1.0.BooleanDifference»

/-! Exact labels for a supplied comparison and collapse tests for the two Boolean relations. -/
set_option autoImplicit false

namespace Anomalon.Ground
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

end Anomalon.Ground

namespace Anomalon.Symmetry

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

end Anomalon.Symmetry
