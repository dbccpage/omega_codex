import Mathlib

namespace LGGR

universe u v w

variable {I : Type u} {V : Type v} {D : Type w}

abbrev Assignment (A : Set V) (Values : Type w) := A → Values
abbrev Relations (S : I → Set V) (Values : Type w) :=
  (i : I) → Set (Assignment (S i) Values)

def FiniteScopes (S : I → Set V) : Prop := ∀ i, (S i).Finite

def Agree {A B : Set V} (a : Assignment A D) (b : Assignment B D) : Prop :=
  ∀ (x : V) (ha : x ∈ A) (hb : x ∈ B), a ⟨x, ha⟩ = b ⟨x, hb⟩

theorem agree_symm {A B : Set V} {a : Assignment A D} {b : Assignment B D}
    (h : Agree a b) : Agree b a := by
  intro x hb ha
  exact (h x ha hb).symm

def DisjointScopes (A B : Set V) : Prop :=
  ∀ x, x ∈ A → x ∈ B → False

theorem agree_of_disjoint {A B : Set V} {a : Assignment A D} {b : Assignment B D}
    (h : DisjointScopes A B) : Agree a b := by
  intro x ha hb
  exact (h x ha hb).elim

def overlapLeft {A B : Set V} (a : Assignment A D) : Assignment (A ∩ B) D :=
  fun x => a ⟨x.1, x.2.1⟩

def overlapRight {A B : Set V} (b : Assignment B D) : Assignment (A ∩ B) D :=
  fun x => b ⟨x.1, x.2.2⟩

theorem agree_iff_overlap_eq {A B : Set V} (a : Assignment A D) (b : Assignment B D) :
    Agree a b ↔ overlapLeft (B := B) a = overlapRight (A := A) b := by
  constructor
  · intro h
    funext x
    exact h x.1 x.2.1 x.2.2
  · intro h x ha hb
    exact congrFun h ⟨x, ⟨ha, hb⟩⟩

def SameProjection {A B : Set V} (L : Set (Assignment A D))
    (M : Set (Assignment B D)) : Prop :=
  (overlapLeft (B := B) '' L) = (overlapRight (A := A) '' M)

theorem sameProjection_iff_matching {A B : Set V}
    (L : Set (Assignment A D)) (M : Set (Assignment B D)) :
    SameProjection L M ↔
      (∀ a ∈ L, ∃ b ∈ M, Agree a b) ∧ (∀ b ∈ M, ∃ a ∈ L, Agree a b) := by
  unfold SameProjection
  constructor
  · intro h
    constructor
    · intro a ha
      have hx : overlapLeft (B := B) a ∈ (overlapLeft (B := B) '' L) := ⟨a, ha, rfl⟩
      rw [h] at hx
      obtain ⟨b, hb, he⟩ := hx
      exact ⟨b, hb, (agree_iff_overlap_eq a b).2 he.symm⟩
    · intro b hb
      have hx : overlapRight (A := A) b ∈ (overlapRight (A := A) '' M) := ⟨b, hb, rfl⟩
      rw [← h] at hx
      obtain ⟨a, ha, he⟩ := hx
      exact ⟨a, ha, (agree_iff_overlap_eq a b).2 he⟩
  · rintro ⟨hL, hM⟩
    apply Set.ext
    intro t
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, he⟩ := hL a ha
      exact ⟨b, hb, ((agree_iff_overlap_eq a b).1 he).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, he⟩ := hM b hb
      exact ⟨a, ha, (agree_iff_overlap_eq a b).1 he⟩

theorem sameProjection_symm {A B : Set V}
    (L : Set (Assignment A D)) (M : Set (Assignment B D))
    (h : SameProjection L M) : SameProjection M L := by
  apply (sameProjection_iff_matching M L).2
  have hm := (sameProjection_iff_matching L M).1 h
  exact ⟨fun b hb => by
      obtain ⟨a, ha, hab⟩ := hm.2 b hb
      exact ⟨a, ha, agree_symm hab⟩,
    fun a ha => by
      obtain ⟨b, hb, hab⟩ := hm.1 a ha
      exact ⟨b, hb, agree_symm hab⟩⟩

theorem sameProjection_of_disjoint {A B : Set V}
    (L : Set (Assignment A D)) (M : Set (Assignment B D))
    (hdisj : DisjointScopes A B) (hL : L.Nonempty) (hM : M.Nonempty) :
    SameProjection L M := by
  apply (sameProjection_iff_matching L M).2
  constructor
  · intro a ha
    obtain ⟨b, hb⟩ := hM
    exact ⟨b, hb, agree_of_disjoint hdisj⟩
  · intro b hb
    obtain ⟨a, ha⟩ := hL
    exact ⟨a, ha, agree_of_disjoint hdisj⟩

def restrictAssignment {A B : Set V} (h : A ⊆ B) (x : Assignment B D) :
    Assignment A D :=
  fun a => x ⟨a.1, h a.2⟩

def leftInclusion (A B : Set V) : A ⊆ A ∪ B :=
  fun _ ha => Or.inl ha

def rightInclusion (A B : Set V) : B ⊆ A ∪ B :=
  fun _ hb => Or.inr hb

open Classical in
noncomputable def gluedAssignment {A B : Set V} (a : Assignment A D) (b : Assignment B D)
    (h : Agree a b) : Assignment (A ∪ B) D :=
  fun x =>
    if hx : (x : V) ∈ A then a ⟨x.1, hx⟩
    else b ⟨x.1, (show x.1 ∈ A ∨ x.1 ∈ B from x.2).resolve_left hx⟩

theorem restrict_glued_left {A B : Set V} (a : Assignment A D) (b : Assignment B D)
    (h : Agree a b) :
    restrictAssignment (leftInclusion A B) (gluedAssignment a b h) = a := by
  funext x
  simp [restrictAssignment, leftInclusion, gluedAssignment]

theorem restrict_glued_right {A B : Set V} (a : Assignment A D) (b : Assignment B D)
    (h : Agree a b) :
    restrictAssignment (rightInclusion A B) (gluedAssignment a b h) = b := by
  funext x
  by_cases hx : (x : V) ∈ A
  · simpa [restrictAssignment, rightInclusion, gluedAssignment, hx] using
      (h x.1 hx x.2)
  · simp [restrictAssignment, rightInclusion, gluedAssignment, hx]

def TwoSolutions {A B : Set V} (L : Set (Assignment A D))
    (M : Set (Assignment B D)) : Set (Assignment (A ∪ B) D) :=
  {x | restrictAssignment (leftInclusion A B) x ∈ L ∧
       restrictAssignment (rightInclusion A B) x ∈ M}

theorem extend_two_scope_root {A B : Set V} (L : Set (Assignment A D))
    (M : Set (Assignment B D)) (h : SameProjection L M)
    {a : Assignment A D} (ha : a ∈ L) :
    ∃ x ∈ TwoSolutions L M,
      restrictAssignment (leftInclusion A B) x = a := by
  have hm := (sameProjection_iff_matching L M).1 h
  obtain ⟨b, hb, hab⟩ := hm.1 a ha
  let x := gluedAssignment a b hab
  refine ⟨x, ?_, ?_⟩
  · change restrictAssignment (leftInclusion A B) x ∈ L ∧
      restrictAssignment (rightInclusion A B) x ∈ M
    rw [restrict_glued_left, restrict_glued_right]
    exact ⟨ha, hb⟩
  · exact restrict_glued_left a b hab

theorem extend_two_scope_leaf {A B : Set V} (L : Set (Assignment A D))
    (M : Set (Assignment B D)) (h : SameProjection L M)
    {b : Assignment B D} (hb : b ∈ M) :
    ∃ x ∈ TwoSolutions L M,
      restrictAssignment (rightInclusion A B) x = b := by
  have hm := (sameProjection_iff_matching L M).1 h
  obtain ⟨a, ha, hab⟩ := hm.2 b hb
  let x := gluedAssignment a b hab
  refine ⟨x, ?_, ?_⟩
  · change restrictAssignment (leftInclusion A B) x ∈ L ∧
      restrictAssignment (rightInclusion A B) x ∈ M
    rw [restrict_glued_left, restrict_glued_right]
    exact ⟨ha, hb⟩
  · exact restrict_glued_right a b hab

theorem two_scope_left_projection {A B : Set V} (L : Set (Assignment A D))
    (M : Set (Assignment B D)) (h : SameProjection L M) :
    (restrictAssignment (leftInclusion A B) '' TwoSolutions L M) = L := by
  apply Set.ext
  intro a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · intro ha
    obtain ⟨x, hx, hroot⟩ := extend_two_scope_root L M h ha
    exact ⟨x, hx, hroot⟩

theorem two_scope_right_projection {A B : Set V} (L : Set (Assignment A D))
    (M : Set (Assignment B D)) (h : SameProjection L M) :
    (restrictAssignment (rightInclusion A B) '' TwoSolutions L M) = M := by
  apply Set.ext
  intro b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · intro hb
    obtain ⟨x, hx, hleaf⟩ := extend_two_scope_leaf L M h hb
    exact ⟨x, hx, hleaf⟩

theorem two_scope_global_nonempty_iff {A B : Set V}
    (L : Set (Assignment A D)) (M : Set (Assignment B D))
    (h : SameProjection L M) :
    (TwoSolutions L M).Nonempty ↔ L.Nonempty ∧ M.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨restrictAssignment (leftInclusion A B) x, hx.1⟩,
      ⟨restrictAssignment (rightInclusion A B) x, hx.2⟩⟩
  · rintro ⟨⟨a, ha⟩, _⟩
    obtain ⟨x, hx, _⟩ := extend_two_scope_root L M h ha
    exact ⟨x, hx⟩

-- Incremental leaf gluing: the leaf meets the old union only within its parent scope.
theorem leaf_gluing {U P B : Set V}
    (parentRelation : Set (Assignment P D)) (leafRelation : Set (Assignment B D))
    (OldValid : Assignment U D → Prop) (old : Assignment U D)
    (hold : OldValid old) (hPU : P ⊆ U)
    (hRI : ∀ x, x ∈ U → x ∈ B → x ∈ P)
    (hParent : restrictAssignment hPU old ∈ parentRelation)
    (hproj : SameProjection parentRelation leafRelation) :
    ∃ x : Assignment (U ∪ B) D,
      OldValid (restrictAssignment (leftInclusion U B) x) ∧
      restrictAssignment (rightInclusion U B) x ∈ leafRelation := by
  have hm := (sameProjection_iff_matching parentRelation leafRelation).1 hproj
  obtain ⟨b, hb, hmatch⟩ := hm.1 (restrictAssignment hPU old) hParent
  have hab : Agree old b := by
    intro v hu hbv
    have hp : v ∈ P := hRI v hu hbv
    simpa [restrictAssignment] using hmatch v hp hbv
  let x := gluedAssignment old b hab
  refine ⟨x, ?_, ?_⟩
  · change OldValid (restrictAssignment (leftInclusion U B) (gluedAssignment old b hab))
    rw [restrict_glued_left]
    exact hold
  · change restrictAssignment (rightInclusion U B) (gluedAssignment old b hab) ∈ leafRelation
    rw [restrict_glued_right]
    exact hb

inductive Reachable {α : Type u} (E : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Reachable E a a
  | step {a b c : α} : E a b → Reachable E b c → Reachable E a c

def OccurrenceEdge (E : I → I → Prop) (S : I → Set V) (v : V) (i j : I) : Prop :=
  E i j ∧ v ∈ S i ∧ v ∈ S j

def RunningIntersection (E : I → I → Prop) (S : I → Set V) : Prop :=
  ∀ v i j, v ∈ S i → v ∈ S j →
    Reachable (OccurrenceEdge E S v) i j

private theorem agree_along_occurrences {S : I → Set V}
    (rows : ∀ i, Assignment (S i) D) (E : I → I → Prop)
    (edgeAgreement : ∀ ⦃i j⦄, E i j → Agree (rows i) (rows j)) (v : V)
    {i j : I} (p : Reachable (OccurrenceEdge E S v) i j)
    (hi : v ∈ S i) (hj : v ∈ S j) :
    rows i ⟨v, hi⟩ = rows j ⟨v, hj⟩ := by
  induction p with
  | refl a =>
      have hsub : (⟨v, hi⟩ : S a) = ⟨v, hj⟩ := by
        apply Subtype.ext
        rfl
      exact congrArg (rows a) hsub
  | @step a b c hab p ih =>
      have hb : v ∈ S b := hab.2.2
      exact (edgeAgreement hab.1 v hi hb).trans (ih hb hj)

theorem agree_of_runningIntersection {S : I → Set V}
    (rows : ∀ i, Assignment (S i) D) (E : I → I → Prop)
    (hRI : RunningIntersection E S)
    (edgeAgreement : ∀ ⦃i j⦄, E i j → Agree (rows i) (rows j)) :
    ∀ i j, Agree (rows i) (rows j) := by
  intro i j v hi hj
  exact agree_along_occurrences rows E edgeAgreement v (hRI v i j hi hj) hi hj

def covered (S : I → Set V) : Set V := {v | ∃ i, v ∈ S i}

def restrictToScope (S : I → Set V) (i : I) (x : Assignment (covered S) D) :
    Assignment (S i) D :=
  fun a => x ⟨a.1, ⟨i, a.2⟩⟩

def Solutions (S : I → Set V) (R : Relations S D) : Set (Assignment (covered S) D) :=
  {x | ∀ i, restrictToScope S i x ∈ R i}

theorem restrictions_agree (S : I → Set V) (x : Assignment (covered S) D) (i j : I) :
    Agree (restrictToScope S i x) (restrictToScope S j x) := by
  intro v hi hj
  rfl

abbrev Owner (S : I → Set V) := (v : covered S) → {i : I // v.1 ∈ S i}

def glueRows {S : I → Set V} (owner : Owner S) (rows : ∀ i, Assignment (S i) D) :
    Assignment (covered S) D :=
  fun v => rows (owner v).1 ⟨v.1, (owner v).2⟩

theorem restrict_glueRows {S : I → Set V} (owner : Owner S)
    (rows : ∀ i, Assignment (S i) D)
    (h : ∀ i j, Agree (rows i) (rows j)) (i : I) :
    restrictToScope S i (glueRows owner rows) = rows i := by
  funext a
  let t : covered S := ⟨a.1, ⟨i, a.2⟩⟩
  exact h (owner t).1 i t.1 (owner t).2 a.2

def EdgeCompatible (E : I → I → Prop) (S : I → Set V)
    (rows : ∀ i, Assignment (S i) D) : Prop :=
  ∀ ⦃i j⦄, E i j → Agree (rows i) (rows j)

theorem globalize_rows {S : I → Set V} (E : I → I → Prop)
    (hRI : RunningIntersection E S) (rows : ∀ i, Assignment (S i) D)
    (hedge : EdgeCompatible E S rows) :
    ∃ x : Assignment (covered S) D, ∀ i, restrictToScope S i x = rows i := by
  classical
  let owner : Owner S := fun v =>
    ⟨Classical.choose v.2, Classical.choose_spec v.2⟩
  let x := glueRows owner rows
  have hall : ∀ i j, Agree (rows i) (rows j) :=
    agree_of_runningIntersection rows E hRI hedge
  exact ⟨x, fun i => restrict_glueRows owner rows hall i⟩

theorem globalize_rows_in_relations {S : I → Set V} {R : Relations S D}
    (E : I → I → Prop) (hRI : RunningIntersection E S)
    (rows : ∀ i, Assignment (S i) D) (hrows : ∀ i, rows i ∈ R i)
    (hedge : EdgeCompatible E S rows) :
    ∃ x ∈ Solutions S R, ∀ i, restrictToScope S i x = rows i := by
  obtain ⟨x, hx⟩ := globalize_rows E hRI rows hedge
  refine ⟨x, ?_, hx⟩
  intro i
  rw [hx i]
  exact hrows i

theorem projection_sound {S : I → Set V} (R : Relations S D) (i : I) :
    (restrictToScope S i '' Solutions S R) ⊆ R i := by
  rintro a ⟨x, hx, rfl⟩
  exact hx i

def ExtendableAt {S : I → Set V} (E : I → I → Prop) (R : Relations S D)
    (i : I) (a : Assignment (S i) D) : Prop :=
  ∃ rows : ∀ j, Assignment (S j) D,
    (∀ j, rows j ∈ R j) ∧ rows i = a ∧ EdgeCompatible E S rows

theorem projection_exact_iff_extendable {S : I → Set V} {R : Relations S D}
    (E : I → I → Prop) (hRI : RunningIntersection E S) (i : I) :
    (restrictToScope S i '' Solutions S R) = R i ↔
      ∀ a, a ∈ R i → ExtendableAt E R i a := by
  constructor
  · intro hexact a ha
    have hin : a ∈ (restrictToScope S i '' Solutions S R) := by
      rw [hexact]
      exact ha
    obtain ⟨x, hx, hroot⟩ := hin
    refine ⟨fun j => restrictToScope S j x, ?_, ?_, ?_⟩
    · intro j
      exact hx j
    · exact hroot
    · intro j k e
      exact restrictions_agree S x j k
  · intro h
    apply Set.Subset.antisymm (projection_sound R i)
    intro a ha
    obtain ⟨rows, hrows, hroot, hedge⟩ := h a ha
    obtain ⟨x, hx, hrestrict⟩ :=
      globalize_rows_in_relations E hRI rows hrows hedge
    refine ⟨x, hx, ?_⟩
    rw [hrestrict i]
    exact hroot

theorem global_nonempty_iff_compatible_family {S : I → Set V} {R : Relations S D}
    (E : I → I → Prop) (hRI : RunningIntersection E S) :
    (Solutions S R).Nonempty ↔
      ∃ rows : ∀ i, Assignment (S i) D,
        (∀ i, rows i ∈ R i) ∧ EdgeCompatible E S rows := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => restrictToScope S i x, ?_, ?_⟩
    · intro i
      exact hx i
    · intro i j e
      exact restrictions_agree S x i j
  · rintro ⟨rows, hrows, hedge⟩
    obtain ⟨x, hx, _⟩ := globalize_rows_in_relations E hRI rows hrows hedge
    exact ⟨x, hx⟩

-- First-match search over the finite list of assignments. `Finset.toList` picks an order by choice,
-- so this is a specification, not executable code; `GeneralGlobalization` has the executable version.
noncomputable def allAssignments {α : Type u} {β : Type v} [Fintype α] [DecidableEq α] [Fintype β] :
    List (α → β) :=
  (Finset.univ : Finset (α → β)).toList

theorem mem_allAssignments {α : Type u} {β : Type v} [Fintype α] [DecidableEq α] [Fintype β]
    (f : α → β) : f ∈ allAssignments (α := α) (β := β) := by
  simp [allAssignments]

def firstSatisfying {α : Type u} (P : α → Prop) [DecidablePred P] :
    List α → Option {a : α // P a}
  | [] => none
  | a :: xs => if h : P a then some ⟨a, h⟩ else firstSatisfying P xs

theorem firstSatisfying_complete {α : Type u} (P : α → Prop) [DecidablePred P]
    {xs : List α} (h : ∃ a, a ∈ xs ∧ P a) :
    ∃ a, firstSatisfying P xs = some a := by
  induction xs with
  | nil =>
      rcases h with ⟨a, ha, _⟩
      simp at ha
  | cons b xs ih =>
      by_cases hb : P b
      · exact ⟨⟨b, hb⟩, by simp [firstSatisfying, hb]⟩
      · rcases h with ⟨a, ha, hPa⟩
        simp only [List.mem_cons] at ha
        rcases ha with hab | ha
        · subst a
          exact (hb hPa).elim
        · obtain ⟨c, hc⟩ := ih ⟨a, ha, hPa⟩
          exact ⟨c, by simpa [firstSatisfying, hb] using hc⟩

noncomputable def finiteLeafExtension {A B : Set V} (a : Assignment A D)
    (M : Set (Assignment B D)) (candidates : List (Assignment B D))
    [DecidablePred (fun b => b ∈ M ∧ Agree a b)] :
    Option (Assignment (A ∪ B) D) :=
  (firstSatisfying (fun b => b ∈ M ∧ Agree a b) candidates).map
    (fun b => gluedAssignment a b.1 b.2.2)

theorem finiteLeafExtension_complete {A B : Set V}
    (L : Set (Assignment A D)) (M : Set (Assignment B D))
    (a : Assignment A D) (candidates : List (Assignment B D))
    [DecidablePred (fun b => b ∈ M ∧ Agree a b)]
    (hproj : SameProjection L M) (ha : a ∈ L)
    (hcomplete : ∀ b, b ∈ M → b ∈ candidates) :
    ∃ x, finiteLeafExtension a M candidates = some x ∧
      restrictAssignment (leftInclusion A B) x = a ∧
      restrictAssignment (rightInclusion A B) x ∈ M := by
  have hm := (sameProjection_iff_matching L M).1 hproj
  obtain ⟨b, hb, hab⟩ := hm.1 a ha
  obtain ⟨w, hw⟩ := firstSatisfying_complete
    (P := fun b => b ∈ M ∧ Agree a b) ⟨b, hcomplete b hb, hb, hab⟩
  let x : Assignment (A ∪ B) D := gluedAssignment a w.1 w.2.2
  refine ⟨x, ?_, ?_, ?_⟩
  · simp [finiteLeafExtension, x, hw]
  · exact restrict_glued_left a w.1 w.2.2
  · change restrictAssignment (rightInclusion A B) (gluedAssignment a w.1 w.2.2) ∈ M
    rw [restrict_glued_right]
    exact w.2.1

-- Three binary inequality constraints around a cycle.
inductive CycleVariable
  | x | y | z
  deriving DecidableEq

instance : Fintype CycleVariable :=
  ⟨{.x, .y, .z}, by intro a; cases a <;> decide⟩

inductive CycleNode
  | xy | yz | zx
  deriving DecidableEq

instance : Fintype CycleNode :=
  ⟨{.xy, .yz, .zx}, by intro a; cases a <;> decide⟩

def cycleFirstVariable : CycleNode → CycleVariable
  | .xy => .x
  | .yz => .y
  | .zx => .z

def cycleSecondVariable : CycleNode → CycleVariable
  | .xy => .y
  | .yz => .z
  | .zx => .x

def cycleScope (i : CycleNode) : Finset CycleVariable :=
  {cycleFirstVariable i, cycleSecondVariable i}

abbrev CycleRow (_i : CycleNode) := Bool × Bool

def unequalPairs : Set (Bool × Bool) := {p | p.1 ≠ p.2}

def cycleRelation (i : CycleNode) : Set (CycleRow i) := unequalPairs

def firstProjection (R : Set (Bool × Bool)) : Set Bool := Prod.fst '' R
def secondProjection (R : Set (Bool × Bool)) : Set Bool := Prod.snd '' R

theorem firstProjection_unequalPairs : firstProjection unequalPairs = Set.univ := by
  ext b
  constructor
  · intro _
    simp
  · intro _
    refine ⟨(b, !b), ?_, rfl⟩
    change b ≠ !b
    cases b <;> decide

theorem secondProjection_unequalPairs : secondProjection unequalPairs = Set.univ := by
  ext b
  constructor
  · intro _
    simp
  · intro _
    refine ⟨(!b, b), ?_, rfl⟩
    change (!b) ≠ b
    cases b <;> decide

theorem unequalPairs_nonempty : unequalPairs.Nonempty := by
  exact ⟨(false, true), by simp [unequalPairs]⟩

theorem cycle_adjacent_projections_agree :
    secondProjection (cycleRelation .xy) = firstProjection (cycleRelation .yz) ∧
    secondProjection (cycleRelation .yz) = firstProjection (cycleRelation .zx) ∧
    secondProjection (cycleRelation .zx) = firstProjection (cycleRelation .xy) := by
  simp [cycleRelation, secondProjection_unequalPairs, firstProjection_unequalPairs]

theorem no_boolean_3_cycle :
    ¬ ∃ x y z : Bool, x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  cases x <;> cases y <;> cases z <;> simp_all

theorem cycle_has_no_global_assignment :
    ¬ ∃ x y z : Bool,
      (x, y) ∈ cycleRelation .xy ∧
      (y, z) ∈ cycleRelation .yz ∧
      (z, x) ∈ cycleRelation .zx := by
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  apply no_boolean_3_cycle
  exact ⟨x, y, z, by simpa [cycleRelation, unequalPairs] using hxy,
    by simpa [cycleRelation, unequalPairs] using hyz,
    by simpa [cycleRelation, unequalPairs] using hzx⟩

-- The path graph left—middle—right, with the shared variable omitted in the middle.
inductive PathNode
  | left | middle | right
  deriving DecidableEq

instance : Fintype PathNode :=
  ⟨{.left, .middle, .right}, by intro a; cases a <;> decide⟩

def pathScope : PathNode → Set Unit
  | .left => Set.univ
  | .middle => ∅
  | .right => Set.univ

def pathRelation : (i : PathNode) → Set (Assignment (pathScope i) Bool)
  | .left => {fun _ => false}
  | .middle => {fun x => False.elim x.2}
  | .right => {fun _ => true}

def PathEdge (i j : PathNode) : Prop :=
  (i = .left ∧ j = .middle) ∨ (i = .middle ∧ j = .left) ∨
  (i = .middle ∧ j = .right) ∨ (i = .right ∧ j = .middle)

theorem path_scopes_finite : FiniteScopes pathScope := by
  intro i
  cases i <;> simp [pathScope]

theorem path_relation_nonempty (i : PathNode) : (pathRelation i).Nonempty := by
  cases i with
  | left => exact ⟨(fun _ => false), by simp [pathRelation]⟩
  | middle => exact ⟨(fun x => False.elim x.2), by simp [pathRelation]⟩
  | right => exact ⟨(fun _ => true), by simp [pathRelation]⟩

theorem path_edge_disjoint_scopes {i j : PathNode} (h : PathEdge i j) :
    DisjointScopes (pathScope i) (pathScope j) := by
  intro x hxi hxj
  rcases h with h | h | h | h
  all_goals rcases h with ⟨rfl, rfl⟩ <;> simp [pathScope] at hxi hxj

theorem path_edge_projection_consistent {i j : PathNode} (h : PathEdge i j) :
    SameProjection (pathRelation i) (pathRelation j) :=
  sameProjection_of_disjoint (pathRelation i) (pathRelation j)
    (path_edge_disjoint_scopes h) (path_relation_nonempty i) (path_relation_nonempty j)

theorem left_middle_edge : PathEdge .left .middle := by
  simp [PathEdge]

theorem middle_left_edge : PathEdge .middle .left := by
  simp [PathEdge]

theorem middle_right_edge : PathEdge .middle .right := by
  simp [PathEdge]

theorem right_middle_edge : PathEdge .right .middle := by
  simp [PathEdge]

theorem path_graph_connected : ∀ i j : PathNode, Reachable PathEdge i j := by
  intro i j
  cases i with
  | left =>
    cases j with
    | left => exact Reachable.refl PathNode.left
    | middle => exact Reachable.step left_middle_edge (Reachable.refl PathNode.middle)
    | right => exact Reachable.step left_middle_edge (Reachable.step middle_right_edge (Reachable.refl PathNode.right))
  | middle =>
    cases j with
    | left => exact Reachable.step middle_left_edge (Reachable.refl PathNode.left)
    | middle => exact Reachable.refl PathNode.middle
    | right => exact Reachable.step middle_right_edge (Reachable.refl PathNode.right)
  | right =>
    cases j with
    | left => exact Reachable.step right_middle_edge (Reachable.step middle_left_edge (Reachable.refl PathNode.left))
    | middle => exact Reachable.step right_middle_edge (Reachable.refl PathNode.middle)
    | right => exact Reachable.refl PathNode.right

theorem path_edge_irreflexive (i : PathNode) : ¬ PathEdge i i := by
  cases i <;> simp [PathEdge]

def pathLocal (i : PathNode) (f : Unit → Bool) : Assignment (pathScope i) Bool :=
  fun x => f x.1

def PathAmbientSolutions : Set (Unit → Bool) :=
  {f | ∀ i, pathLocal i f ∈ pathRelation i}

theorem path_has_no_global_solution : PathAmbientSolutions = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro f hf
  have hleft : pathLocal .left f = (fun _ => false) := by
    simpa [pathRelation] using hf .left
  have hright : pathLocal .right f = (fun _ => true) := by
    simpa [pathRelation] using hf .right
  have hfalse : f () = false := by
    have h := congrFun hleft ⟨(), by simp [pathScope]⟩
    simpa [pathLocal] using h
  have htrue : f () = true := by
    have h := congrFun hright ⟨(), by simp [pathScope]⟩
    simpa [pathLocal] using h
  have hcontr : false = true := hfalse.symm.trans htrue
  cases hcontr

theorem path_edge_nonempty_consistent_but_no_global :
    (∀ i, (pathRelation i).Nonempty) ∧
    (∀ ⦃i j⦄, PathEdge i j → SameProjection (pathRelation i) (pathRelation j)) ∧
    PathAmbientSolutions = ∅ := by
  exact ⟨path_relation_nonempty, (by
      intro i j h
      exact path_edge_projection_consistent h), path_has_no_global_solution⟩

def pathOccurrenceEdge (v : Unit) (i j : PathNode) : Prop :=
  PathEdge i j ∧ v ∈ pathScope i ∧ v ∈ pathScope j

theorem path_left_has_no_occurrence_edge (j : PathNode) :
    ¬ pathOccurrenceEdge () .left j := by
  cases j <;> simp [pathOccurrenceEdge, PathEdge, pathScope]

theorem no_reachable_of_no_outgoing {α : Type u} {E : α → α → Prop} {a b : α}
    (hne : a ≠ b) (hout : ∀ j, E a j → False) : ¬ Reachable E a b := by
  intro h
  cases h with
  | refl => exact hne rfl
  | step hab _ => exact hout _ hab

theorem path_running_intersection_fails : ¬ RunningIntersection PathEdge pathScope := by
  intro hRI
  have hp : Reachable (OccurrenceEdge PathEdge pathScope ()) .left .right :=
    hRI () .left .right (by simp [pathScope]) (by simp [pathScope])
  have hout : ∀ j, OccurrenceEdge PathEdge pathScope () .left j → False := by
    intro j h
    exact (path_left_has_no_occurrence_edge j) h
  exact no_reachable_of_no_outgoing (by decide) hout hp

#print axioms extend_two_scope_root
#print axioms leaf_gluing
#print axioms globalize_rows_in_relations
#print axioms projection_exact_iff_extendable
#print axioms global_nonempty_iff_compatible_family
#print axioms finiteLeafExtension_complete
#print axioms cycle_has_no_global_assignment
#print axioms path_edge_nonempty_consistent_but_no_global
#print axioms path_running_intersection_fails

end LGGR
