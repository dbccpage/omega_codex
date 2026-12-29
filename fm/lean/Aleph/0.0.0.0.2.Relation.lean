import Aleph.«0.0.0.0.1.Mark»

/-!
# Aleph.Relation — one relational interface

AuthorityEffect: None.

`ofComparison` builds a relation from a supplied comparison and a supplied
criterion. `trivialOnMark` is the instance on the mark presentation: the
comparison returns the token, and the criterion holds of that token.
Comparison and the criterion are data for that instance, not further carriers.

`Irrefl` is the diagonal condition. `Witnessed` stores an irreflexive relation
and a related pair. The pair is data. `irrefl_witness_ne` states that the
stored endpoints differ.

An irreflexive relation on a subsingleton has no related pair. The mark
presentation is a subsingleton, so it has no `Witnessed` value. Relations on
the empty carrier are irreflexive and symmetric because there is no element
to relate.

The reading address `0.0.0.0.1` is not a parent, not a value of S(n), and not
a dimension.

Terms: the relation, or the comparison and criterion, are supplied. An
arbitrary comparison is not given symmetry or transitivity.
-/

set_option autoImplicit false

namespace Aleph.Relation

universe u v w

/-- A binary relation on a carrier. -/
abbrev On (X : Type u) : Type u := X → X → Prop

/-- Apply a comparison, then a criterion. -/
def ofComparison {X : Type u} {R : Type v} (c : X → X → R) (s : R → Prop) : On X :=
  fun a b => s (c a b)

/-- Criterion-indexed judgment of sameness over a supplied comparison. -/
def SameAt {X : Type u} {R : Type v} {A : Type w}
    (c : X → X → R) (judge : A → R → Prop) (criterion : A) (a b : X) : Prop :=
  judge criterion (c a b)

theorem sameAt_ofComparison {X : Type u} {R : Type v} {A : Type w}
    (c : X → X → R) (judge : A → R → Prop) (criterion : A) (a b : X) :
    SameAt c judge criterion a b ↔ ofComparison c (judge criterion) a b := Iff.rfl

/-- Canonical relation pushforward along a map. -/
def Push {α : Type u} {β : Type v} (r : On α) (f : α → β) : On β :=
  fun x y => ∃ a b, r a b ∧ f a = x ∧ f b = y

/-- Canonical universe-polymorphic difference observer: a comparison readout
`delta : X → X → R` with a zero predicate carrying equivalence laws. -/
structure DiffObs (X : Type u) (R : Type v) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

/-- The observer's zero relation. -/
def ZeroRel {X : Type u} {R : Type v} (O : DiffObs X R) (x y : X) : Prop :=
  O.Zero (O.delta x y)

/-- `ZeroRel` is an equivalence relation by the three observer laws. -/
theorem zeroRel_equivalence {X : Type u} {R : Type v} (O : DiffObs X R) :
    Equivalence (ZeroRel O) :=
  ⟨O.zero_refl, fun h => O.zero_symm h, fun h1 h2 => O.zero_trans h1 h2⟩

/-- Kernel observer of a view `v : X → V`: zero iff the views agree. -/
def kernelObs {X : Type u} {V : Type v} (view : X → V) : DiffObs X (V × V) where
  delta x y := (view x, view y)
  Zero p := p.1 = p.2
  zero_refl _ := rfl
  zero_symm h := h.symm
  zero_trans h1 h2 := h1.trans h2

theorem kernel_zeroRel {X : Type u} {V : Type v} (view : X → V) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

/-- A non-transitive relation admits no exact labeling into any carrier.
(Rescued from retired `0.0.2.1.4.RelationLabels`.) -/
theorem no_exact_labels_of_nontransitive {X : Type u} {L : Type v}
    (r : On X) {a b c : X}
    (ab : r a b) (bc : r b c) (ac : ¬ r a c) :
    ¬ ∃ q : X → L, ∀ x y, q x = q y ↔ r x y := by
  rintro ⟨q, exactLabels⟩
  exact ac ((exactLabels a c).mp
    (((exactLabels a b).mpr ab).trans ((exactLabels b c).mpr bc)))

/-- Three-point path adjacency: reflexive and symmetric, not transitive. -/
def path3 (x y : Fin 3) : Prop := x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1

theorem path3_refl_symm :
    (∀ x : Fin 3, path3 x x) ∧ (∀ x y : Fin 3, path3 x y → path3 y x) :=
  ⟨fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩, fun _ _ h => h.symm⟩

theorem path3_has_no_exact_labels (L : Type u) :
    ¬ ∃ q : Fin 3 → L, ∀ x y, q x = q y ↔ path3 x y :=
  no_exact_labels_of_nontransitive path3 (a := 0) (b := 1) (c := 2)
    (by unfold path3; decide) (by unfold path3; decide) (by unfold path3; decide)

/-- A map preserves a supplied relation. -/
def Preserves {X : Type u} {Y : Type v}
    (P : X → X → Prop) (Q : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ a b, P a b → Q (f a) (f b)

/-- A map reflects a supplied relation. -/
def Reflects {X : Type u} {Y : Type v}
    (P : X → X → Prop) (Q : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ a b, Q (f a) (f b) → P a b

/-- One criterion refines another when every result it accepts is accepted by the latter. -/
def CriterionRefines {R : Type v} {A : Type w}
    (judge : A → R → Prop) (strong weak : A) : Prop :=
  ∀ result, judge strong result → judge weak result

/-- Criteria are equivalent when they make the same judgment on every result. -/
def CriterionEquivalent {R : Type v} {A : Type w}
    (judge : A → R → Prop) (left right : A) : Prop :=
  CriterionRefines judge left right ∧ CriterionRefines judge right left

theorem criterionRefines_refl {R : Type v} {A : Type w}
    (judge : A → R → Prop) (criterion : A) : CriterionRefines judge criterion criterion :=
  fun _ h => h

theorem criterionRefines_trans {R : Type v} {A : Type w}
    {judge : A → R → Prop} {first middle last : A}
    (h₁ : CriterionRefines judge first middle) (h₂ : CriterionRefines judge middle last) :
    CriterionRefines judge first last :=
  fun result h => h₂ result (h₁ result h)

theorem criterionEquivalent_iff {R : Type v} {A : Type w}
    {judge : A → R → Prop} {left right : A} :
    CriterionEquivalent judge left right ↔ ∀ result, judge left result ↔ judge right result := by
  constructor
  · intro h result
    exact ⟨h.1 result, h.2 result⟩
  · intro h
    exact ⟨fun result hr => (h result).mp hr, fun result hr => (h result).mpr hr⟩

theorem criterion_disagreement_no_unindexed {R : Type v} {A : Type w}
    (judge : A → R → Prop) {left right : A} {result : R}
    (accepted : judge left result) (refused : ¬ judge right result) :
    ¬ ∃ unindexed : R → Prop,
      (unindexed result ↔ judge left result) ∧ (unindexed result ↔ judge right result) := by
  rintro ⟨unindexed, hleft, hright⟩
  exact refused (hright.mp (hleft.mpr accepted))

theorem sameAt_need_not_be_reflexive :
    ¬ ∀ a : Unit,
      SameAt (fun _ _ : Unit => false) (fun (_ : Unit) (_ : Bool) => False) () a a := by
  intro h
  exact h ()

/-- The greatest common lower bound requires every supplied criterion.
Use a pair as the result to combine relations. -/
def infCriterion {R : Type v} {I : Type w} (P : I → R → Prop) : R → Prop :=
  fun result => ∀ i, P i result

/-- The least common upper bound accepts any witnessed alternative. -/
def supCriterion {R : Type v} {I : Type w} (P : I → R → Prop) : R → Prop :=
  fun result => ∃ i, P i result

theorem infCriterion_refines {R : Type v} {I : Type w} (P : I → R → Prop) (i : I) :
    CriterionRefines id (infCriterion P) (P i) :=
  fun _ h => h i

theorem refines_infCriterion {R : Type v} {I : Type w} {P : I → R → Prop}
    {Q : R → Prop} (h : ∀ i, CriterionRefines id Q (P i)) :
    CriterionRefines id Q (infCriterion P) :=
  fun result hQ i => h i result hQ

theorem refines_supCriterion {R : Type v} {I : Type w} (P : I → R → Prop) (i : I) :
    CriterionRefines id (P i) (supCriterion P) :=
  fun _ h => ⟨i, h⟩

theorem supCriterion_refines {R : Type v} {I : Type w} {P : I → R → Prop}
    {Q : R → Prop} (h : ∀ i, CriterionRefines id (P i) Q) :
    CriterionRefines id (supCriterion P) Q :=
  fun result ⟨i, hP⟩ => h i result hP

/-- A family of two singleton criteria contains neither its infimum nor its supremum,
even up to criterion equivalence. -/
theorem criterion_bounds_need_not_be_represented :
    let P := fun (i b : Bool) => b = i
    (¬ ∃ i, CriterionEquivalent id (P i) (infCriterion P)) ∧
    (¬ ∃ i, CriterionEquivalent id (P i) (supCriterion P)) := by
  dsimp only
  constructor
  · rintro ⟨i, hi, _⟩
    have bad := hi i rfl (!i)
    cases i <;> cases bad
  · rintro ⟨i, _, hi⟩
    have bad := hi (!i) ⟨!i, rfl⟩
    cases i <;> cases bad

/-- Successive refinement implies refinement across any finite interval. -/
theorem criterionRefines_of_succ {R : Type v} {P : Nat → R → Prop}
    (step : ∀ n, CriterionRefines P (n + 1) n) {m n : Nat} (hmn : m ≤ n) :
    CriterionRefines P n m := by
  induction hmn with
  | refl => exact criterionRefines_refl P _
  | step _ ih => exact criterionRefines_trans (step _) ih

/-- Attainment requires a witness meeting both the supplied terms and the criterion. -/
def Attainable {R : Type v} (terms P : R → Prop) : Prop :=
  ∃ result, terms result ∧ P result

/-- An unattainable conjunction rules out every attainable common lower bound.
This implication holds whether or not each member is attainable or the family is nested. -/
theorem no_attainable_common_lower_bound {R : Type v} {I : Type w}
    {terms : R → Prop} {P : I → R → Prop}
    (h : ¬ Attainable terms (infCriterion P)) :
    ¬ ∃ Q : R → Prop, Attainable terms Q ∧ ∀ i, CriterionRefines id Q (P i) := by
  rintro ⟨Q, ⟨result, hterms, hQ⟩, hlower⟩
  exact h ⟨result, hterms, refines_infCriterion hlower result hQ⟩

/-- Pullback (inverse image) of a relation along a map. -/
def Pull {α : Type u} {β : Type v} (s : On β) (f : α → β) : On α :=
  fun a b => s (f a) (f b)

/-- Direct-image / pullback Galois connection (adjunction): `Push r f ≤ s ↔ r ≤ Pull s f`. -/
theorem push_le_iff_le_pull {α : Type u} {β : Type v}
    (r : On α) (s : On β) (f : α → β) :
    (∀ x y, Push r f x y → s x y) ↔ (∀ a b, r a b → Pull s f a b) := by
  constructor
  · intro h a b hab
    exact h (f a) (f b) ⟨a, b, hab, rfl, rfl⟩
  · rintro h x y ⟨a, b, hab, rfl, rfl⟩
    exact h a b hab

theorem preserves_iff_push_le {α : Type u} {β : Type v}
    (r : On α) (s : On β) (f : α → β) :
    Preserves r s f ↔ ∀ x y, Push r f x y → s x y :=
  (push_le_iff_le_pull r s f).symm

theorem preserves_iff_le_pull {α : Type u} {β : Type v}
    (r : On α) (s : On β) (f : α → β) :
    Preserves r s f ↔ ∀ a b, r a b → Pull s f a b :=
  Iff.rfl

theorem reflects_iff_pull_le {α : Type u} {β : Type v}
    (r : On α) (s : On β) (f : α → β) :
    Reflects r s f ↔ ∀ a b, Pull s f a b → r a b :=
  Iff.rfl

/-- Unit of the `Push ⊣ Pull` Galois connection: `r ≤ Pull (Push r f) f`. -/
theorem le_pull_push {α : Type u} {β : Type v}
    (r : On α) (f : α → β) (a b : α) (hab : r a b) :
    Pull (Push r f) f a b :=
  ⟨a, b, hab, rfl, rfl⟩

/-- Counit of the `Push ⊣ Pull` Galois connection: `Push (Pull s f) f ≤ s`. -/
theorem push_pull_le {α : Type u} {β : Type v}
    (s : On β) (f : α → β) (x y : β) (h : Push (Pull s f) f x y) :
    s x y := by
  rcases h with ⟨a, b, hab, rfl, rfl⟩
  exact hab

/-- A labeling `q : X → L` exactly represents `r` when relation membership is label equality. -/
def ExactLabel {X : Type u} {L : Type v} (r : On X) (q : X → L) : Prop :=
  ∀ x y, q x = q y ↔ r x y

theorem exactLabel_iff_pull_eq {X : Type u} {L : Type v} (r : On X) (q : X → L) :
    ExactLabel r q ↔ ∀ x y, Pull Eq q x y ↔ r x y :=
  Iff.rfl

theorem exactLabel_implies_equivalence {X : Type u} {L : Type v}
    (r : On X) (q : X → L) (h : ExactLabel r q) : Equivalence r where
  refl x := (h x x).mp rfl
  symm hxy := (h _ _).mp ((h _ _).mpr hxy).symm
  trans hxy hyz := (h _ _).mp (((h _ _).mpr hxy).trans ((h _ _).mpr hyz))

/-- Bottom criterion (empty predicate) in the refinement lattice. -/
def botCriterion {R : Type v} : R → Prop := fun _ => False

/-- Top criterion (universal predicate) in the refinement lattice. -/
def topCriterion {R : Type v} : R → Prop := fun _ => True

theorem botCriterion_refines {R : Type v} (P : R → Prop) :
    CriterionRefines id botCriterion P :=
  fun _ h => False.elim h

theorem refines_topCriterion {R : Type v} (P : R → Prop) :
    CriterionRefines id P topCriterion :=
  fun _ _ => trivial

#print axioms push_le_iff_le_pull
#print axioms preserves_iff_push_le
#print axioms preserves_iff_le_pull
#print axioms reflects_iff_pull_le
#print axioms le_pull_push
#print axioms push_pull_le
#print axioms exactLabel_iff_pull_eq
#print axioms exactLabel_implies_equivalence
#print axioms botCriterion_refines
#print axioms refines_topCriterion

/-- Mark comparison. Both arguments are discarded. The result is the token. -/
def markComparison (_ _ : Aleph.Mark.Presentation) : Aleph.Mark.Presentation :=
  Aleph.Mark.token

/-- Criterion for the mark comparison. It holds of the token. -/
def markCriterion (_ : Aleph.Mark.Presentation) : Prop := True

/-- Trivial relation on the mark presentation. -/
def trivialOnMark : On Aleph.Mark.Presentation :=
  ofComparison markComparison markCriterion

/-- The trivial mark relation holds of every supplied pair of tokens. -/
theorem trivialOnMark_holds (a b : Aleph.Mark.Presentation) : trivialOnMark a b :=
  True.intro

/-- The mark comparison returns the token. Both arguments are discarded. -/
theorem markComparison_const (a b : Aleph.Mark.Presentation) :
    markComparison a b = Aleph.Mark.token :=
  rfl

/-- No element is related to itself. -/
def Irrefl {α : Type u} (r : On α) : Prop := ∀ x, ¬ r x x

/-- The relation reads the same in both directions. -/
def Symm {α : Type u} (r : On α) : Prop := ∀ x y, r x y → r y x

/-- The endpoints of a related pair of an irreflexive relation differ. -/
theorem irrefl_witness_ne {α : Type u} {r : On α} (h : Irrefl r) {a b : α}
    (hab : r a b) : a ≠ b := by
  intro e
  subst e
  exact h a hab

/-- Irreflexive relation with a related pair stored as data. -/
structure Witnessed (α : Type u) where
  r : On α
  irrefl : Irrefl r
  left : α
  right : α
  holds : r left right

/-- The stored endpoints of a witnessed irreflexive relation differ. -/
theorem witnessed_endpoints_ne {α : Type u} (w : Witnessed α) : w.left ≠ w.right :=
  irrefl_witness_ne w.irrefl w.holds

/-- An irreflexive relation on a subsingleton has no related pair. -/
theorem subsingleton_irrefl_no_pair {α : Type u} [Subsingleton α] (r : On α)
    (h : Irrefl r) : ¬ ∃ a b, r a b :=
  fun ⟨a, b, hab⟩ => irrefl_witness_ne h hab (Subsingleton.elim a b)

/-- The mark presentation has no witnessed irreflexive relation. -/
theorem mark_no_witnessed : ¬ Nonempty (Witnessed Aleph.Mark.Presentation) := by
  intro ⟨w⟩
  exact subsingleton_irrefl_no_pair w.r w.irrefl ⟨w.left, w.right, w.holds⟩

/-- Every relation on the empty carrier is irreflexive. -/
theorem empty_irrefl (r : On Aleph.EmptyCarrier.Presentation) : Irrefl r :=
  fun x => nomatch x

/-- Every relation on the empty carrier is symmetric. -/
theorem empty_symm (r : On Aleph.EmptyCarrier.Presentation) : Symm r :=
  fun x => nomatch x

/-- Directed pair on `Bool`: `false` relates to `true`, and not the reverse. -/
def directed (x y : Bool) : Prop := x = false ∧ y = true

theorem directed_irrefl : Irrefl directed := by
  intro x hx
  cases x with
  | false => cases hx.2
  | true => cases hx.1

theorem directed_holds : directed false true := ⟨rfl, rfl⟩

#print axioms trivialOnMark_holds
#print axioms sameAt_ofComparison
#print axioms markComparison_const
#print axioms irrefl_witness_ne
#print axioms witnessed_endpoints_ne
#print axioms subsingleton_irrefl_no_pair
#print axioms mark_no_witnessed
#print axioms empty_irrefl
#print axioms empty_symm
#print axioms directed_irrefl
#print axioms directed_holds

#print axioms criterionRefines_refl
#print axioms criterionRefines_trans
#print axioms criterionEquivalent_iff
#print axioms criterion_disagreement_no_unindexed
#print axioms sameAt_need_not_be_reflexive
#print axioms infCriterion_refines
#print axioms refines_infCriterion
#print axioms refines_supCriterion
#print axioms supCriterion_refines
#print axioms criterion_bounds_need_not_be_represented
#print axioms criterionRefines_of_succ
#print axioms zeroRel_equivalence
#print axioms kernel_zeroRel
#print axioms no_exact_labels_of_nontransitive
#print axioms path3_refl_symm
#print axioms path3_has_no_exact_labels
#print axioms no_attainable_common_lower_bound

end Aleph.Relation

namespace Aleph

universe u v

/-- The image of a relation along a map: two points are related when some related pair maps to them. -/
def Push {H : Type u} {R : Type v} (r : H → H → Prop) (f : H → R) (u v : R) : Prop :=
  ∃ a b, r a b ∧ f a = u ∧ f b = v

end Aleph

namespace Aleph.Relation

/-- Deduplicating insertion: the admitted collections are sets, so
re-admission is a no-op. -/
def insertNew {α : Type} [DecidableEq α] (l : List α) (a : α) : List α :=
  if a ∈ l then l else l ++ [a]

@[simp] theorem insertNew_nil {α : Type} [DecidableEq α] (a : α) :
    insertNew [] a = [a] := rfl

theorem insertNew_of_not_mem {α : Type} [DecidableEq α] {l : List α}
    {a : α} (h : a ∉ l) : insertNew l a = l ++ [a] := by
  simp [insertNew, h]

theorem insertNew_of_mem {α : Type} [DecidableEq α] {l : List α}
    {a : α} (h : a ∈ l) : insertNew l a = l := by
  simp [insertNew, h]

/-- Membership after deduplicating insertion. -/
theorem mem_insertNew {α : Type} [DecidableEq α] {l : List α} {a x : α} :
    x ∈ insertNew l a ↔ x ∈ l ∨ x = a := by
  by_cases h : a ∈ l
  · rw [insertNew_of_mem h]
    constructor
    · exact Or.inl
    · intro hx
      cases hx with
      | inl hx => exact hx
      | inr hx => exact hx ▸ h
  · rw [insertNew_of_not_mem h]
    simp [List.mem_append]

/-- Inserting the same element a second time has no effect. -/
theorem insertNew_idempotent {α : Type} [DecidableEq α] (l : List α) (a : α) :
    insertNew (insertNew l a) a = insertNew l a :=
  insertNew_of_mem (mem_insertNew.mpr (Or.inr rfl))

end Aleph.Relation

/-! ## Public theorem axiom census -/

#print axioms Aleph.Relation.insertNew_idempotent
#print axioms Aleph.Relation.insertNew_nil
#print axioms Aleph.Relation.insertNew_of_mem
#print axioms Aleph.Relation.insertNew_of_not_mem
#print axioms Aleph.Relation.mem_insertNew
