import AnomalonV000.Core
import AnomalonV000.TreewidthGluing

set_option autoImplicit false

/-!
# AnomalonV000.GeneralGlobalization

AuthorityEffect: None.
Terms: `AnomalonV000.Core`, `AnomalonV000.TreewidthGluing` (`Init` only).
Zero Mathlib, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`.

Adversarial integration and completion of Fugu derivation `005_acyclic_globalization.lean`:
1. Arbitrary-index/variable/domain sheaf/relational gluing (`Scope`, `Assignment`,
   `Agree`, `SameProjection`, `TwoSolutions`, `leaf_gluing`, `RunningIntersection`,
   `globalize_rows_with_owner` [constructive, zero choice!], `globalize_rows`,
   `projection_exact_iff_extendable`, `global_nonempty_iff_compatible_family`).
2. Genuinely executable `finiteLeafExtension` over caller-supplied `candidates : List _`
   (fixing `005`'s noncomputable `Finset.toList`).
3. Both `005` countermodels: `cycle_has_no_global_assignment` (`CM29`) and
   `path_edge_nonempty_consistent_but_no_global` + `path_running_intersection_fails`.
4. **Completed multi-node acyclic globalization theorem** (`ScopeTree`, `TreeHasRIP`,
   `TreeEdgeSameProj`, `scopeTree_projection_exact`, `scopeTree_global_nonempty_iff`),
   plus infinite-domain witness `scopeTree_nat_chain_witness` and bridge to
   `AnomalonV000.TreewidthGluing.TDNode` (`tdNodeToScopeTree`, `allBagsValid_iff_allNodesValid`,
   `hasRIP_implies_treeHasRIP`).
-/

namespace AnomalonV000.GeneralGlobalization

open AnomalonV000.Core
open AnomalonV000.TreewidthGluing

/-! ## 1. Arbitrary-carrier relational / sheaf gluing (`005`) -/

section CoreSheaf

variable {I V D : Type}

abbrev Scope (V : Type) := V → Prop
abbrev Assignment (A : Scope V) (D : Type) := {x : V // A x} → D
abbrev Relations (S : I → Scope V) (D : Type) := (i : I) → Assignment (S i) D → Prop

def Agree {A B : Scope V} (a : Assignment A D) (b : Assignment B D) : Prop :=
  ∀ (x : V) (ha : A x) (hb : B x), a ⟨x, ha⟩ = b ⟨x, hb⟩

theorem agree_symm {A B : Scope V} {a : Assignment A D} {b : Assignment B D}
    (h : Agree a b) : Agree b a :=
  fun x hb ha => (h x ha hb).symm

def DisjointScopes (A B : Scope V) : Prop := ∀ x, A x → B x → False

theorem agree_of_disjoint {A B : Scope V} {a : Assignment A D} {b : Assignment B D}
    (h : DisjointScopes A B) : Agree a b :=
  fun x ha hb => False.elim (h x ha hb)

def overlapLeft {A B : Scope V} (a : Assignment A D) : Assignment (fun x => A x ∧ B x) D :=
  fun x => a ⟨x.1, x.2.1⟩

def overlapRight {A B : Scope V} (b : Assignment B D) : Assignment (fun x => A x ∧ B x) D :=
  fun x => b ⟨x.1, x.2.2⟩

theorem agree_iff_overlap_eq {A B : Scope V} (a : Assignment A D) (b : Assignment B D) :
    Agree a b ↔ overlapLeft (B := B) a = overlapRight (A := A) b :=
  ⟨fun h => funext fun x => h x.1 x.2.1 x.2.2,
   fun h x ha hb => congrFun h ⟨x, ⟨ha, hb⟩⟩⟩

def SameProjection {A B : Scope V} (L : Assignment A D → Prop) (M : Assignment B D → Prop) : Prop :=
  ∀ t, (∃ a, L a ∧ overlapLeft (B := B) a = t) ↔ (∃ b, M b ∧ overlapRight (A := A) b = t)

theorem sameProjection_iff_matching {A B : Scope V}
    (L : Assignment A D → Prop) (M : Assignment B D → Prop) :
    SameProjection L M ↔
      (∀ a, L a → ∃ b, M b ∧ Agree a b) ∧ (∀ b, M b → ∃ a, L a ∧ Agree a b) := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨b, hb, he⟩ := (h (overlapLeft (B := B) a)).mp ⟨a, ha, rfl⟩
      exact ⟨b, hb, (agree_iff_overlap_eq a b).mpr he.symm⟩
    · obtain ⟨a, ha, he⟩ := (h (overlapRight (A := A) b)).mpr ⟨b, hb, rfl⟩
      exact ⟨a, ha, (agree_iff_overlap_eq a b).mpr he⟩
  · rintro ⟨hL, hM⟩ t
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := hL a ha
      exact ⟨b, hb, ((agree_iff_overlap_eq a b).mp hab).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, hab⟩ := hM b hb
      exact ⟨a, ha, (agree_iff_overlap_eq a b).mp hab⟩

theorem sameProjection_symm {A B : Scope V} {L : Assignment A D → Prop} {M : Assignment B D → Prop}
    (h : SameProjection L M) : SameProjection M L := by
  rw [sameProjection_iff_matching] at h ⊢
  exact ⟨fun b hb => let ⟨a, ha, hab⟩ := h.2 b hb; ⟨a, ha, agree_symm hab⟩,
         fun a ha => let ⟨b, hb, hab⟩ := h.1 a ha; ⟨b, hb, agree_symm hab⟩⟩

theorem sameProjection_of_disjoint {A B : Scope V}
    {L : Assignment A D → Prop} {M : Assignment B D → Prop}
    (hdisj : DisjointScopes A B) (hL : ∃ a, L a) (hM : ∃ b, M b) :
    SameProjection L M := by
  rw [sameProjection_iff_matching]
  exact ⟨fun _ _ => let ⟨b, hb⟩ := hM; ⟨b, hb, agree_of_disjoint hdisj⟩,
         fun _ _ => let ⟨a, ha⟩ := hL; ⟨a, ha, agree_of_disjoint hdisj⟩⟩

def restrictAssignment {A B : Scope V} (h : ∀ x, A x → B x) (x : Assignment B D) :
    Assignment A D :=
  fun a => x ⟨a.1, h a.1 a.2⟩

def gluedAssignment {A B : Scope V} [DecidablePred A]
    (a : Assignment A D) (b : Assignment B D) : Assignment (fun x => A x ∨ B x) D :=
  fun x =>
    if hx : A x.1 then a ⟨x.1, hx⟩
    else b ⟨x.1, x.2.resolve_left hx⟩

theorem restrict_glued_left {A B : Scope V} [DecidablePred A]
    (a : Assignment A D) (b : Assignment B D) :
    restrictAssignment (fun _ h => Or.inl h) (gluedAssignment a b) = a := by
  funext x
  dsimp only [restrictAssignment, gluedAssignment]
  exact dite_eq_left x.2

theorem restrict_glued_right {A B : Scope V} [DecidablePred A]
    (a : Assignment A D) (b : Assignment B D) (h : Agree a b) :
    restrictAssignment (fun _ h => Or.inr h) (gluedAssignment a b) = b := by
  funext x
  dsimp only [restrictAssignment, gluedAssignment]
  by_cases hx : A x.1
  · rw [dite_eq_left hx]; exact h x.1 hx x.2
  · rw [dite_eq_right hx]

def TwoSolutions {A B : Scope V} (L : Assignment A D → Prop) (M : Assignment B D → Prop)
    (x : Assignment (fun v => A v ∨ B v) D) : Prop :=
  L (restrictAssignment (fun _ h => Or.inl h) x) ∧
  M (restrictAssignment (fun _ h => Or.inr h) x)

theorem extend_two_scope_root {A B : Scope V} [DecidablePred A]
    {L : Assignment A D → Prop} {M : Assignment B D → Prop}
    (h : SameProjection L M) {a : Assignment A D} (ha : L a) :
    ∃ x, TwoSolutions L M x ∧ restrictAssignment (fun _ h => Or.inl h) x = a := by
  obtain ⟨b, hb, hab⟩ := ((sameProjection_iff_matching L M).mp h).1 a ha
  refine ⟨gluedAssignment a b, ?_, restrict_glued_left a b⟩
  change L (restrictAssignment _ _) ∧ M (restrictAssignment _ _)
  rw [restrict_glued_left, restrict_glued_right a b hab]
  exact ⟨ha, hb⟩

theorem extend_two_scope_leaf {A B : Scope V} [DecidablePred A]
    {L : Assignment A D → Prop} {M : Assignment B D → Prop}
    (h : SameProjection L M) {b : Assignment B D} (hb : M b) :
    ∃ x, TwoSolutions L M x ∧ restrictAssignment (fun _ h => Or.inr h) x = b := by
  obtain ⟨a, ha, hab⟩ := ((sameProjection_iff_matching L M).mp h).2 b hb
  refine ⟨gluedAssignment a b, ?_, restrict_glued_right a b hab⟩
  change L (restrictAssignment _ _) ∧ M (restrictAssignment _ _)
  rw [restrict_glued_left, restrict_glued_right a b hab]
  exact ⟨ha, hb⟩

theorem two_scope_global_nonempty_iff {A B : Scope V} [DecidablePred A]
    {L : Assignment A D → Prop} {M : Assignment B D → Prop}
    (h : SameProjection L M) :
    (∃ x, TwoSolutions L M x) ↔ (∃ a, L a) ∧ (∃ b, M b) := by
  constructor
  · rintro ⟨x, hxL, hxM⟩
    exact ⟨⟨_, hxL⟩, ⟨_, hxM⟩⟩
  · rintro ⟨⟨a, ha⟩, _⟩
    obtain ⟨x, hx, _⟩ := extend_two_scope_root h ha
    exact ⟨x, hx⟩

theorem leaf_gluing {U P B : Scope V} [DecidablePred U]
    (parentRel : Assignment P D → Prop) (leafRel : Assignment B D → Prop)
    (OldValid : Assignment U D → Prop) (old : Assignment U D)
    (hold : OldValid old) (hPU : ∀ x, P x → U x)
    (hRI : ∀ x, U x → B x → P x)
    (hParent : parentRel (restrictAssignment hPU old))
    (hproj : SameProjection parentRel leafRel) :
    ∃ x : Assignment (fun v => U v ∨ B v) D,
      OldValid (restrictAssignment (fun _ h => Or.inl h) x) ∧
      leafRel (restrictAssignment (fun _ h => Or.inr h) x) := by
  obtain ⟨b, hb, hmatch⟩ := ((sameProjection_iff_matching parentRel leafRel).mp hproj).1 _ hParent
  have hab : Agree old b := fun v hu hbv => hmatch v (hRI v hu hbv) hbv
  refine ⟨gluedAssignment old b, ?_, ?_⟩
  · rw [restrict_glued_left]; exact hold
  · rw [restrict_glued_right old b hab]; exact hb

/-! ### Running intersection and arbitrary-index globalization -/

inductive Reachable {α : Type} (E : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Reachable E a a
  | step {a b c : α} : E a b → Reachable E b c → Reachable E a c

def OccurrenceEdge (E : I → I → Prop) (S : I → Scope V) (v : V) (i j : I) : Prop :=
  E i j ∧ S i v ∧ S j v

def RunningIntersection (E : I → I → Prop) (S : I → Scope V) : Prop :=
  ∀ v i j, S i v → S j v → Reachable (OccurrenceEdge E S v) i j

private theorem agree_along_occurrences {S : I → Scope V}
    (rows : ∀ i, Assignment (S i) D) (E : I → I → Prop)
    (hedge : ∀ ⦃i j⦄, E i j → Agree (rows i) (rows j)) (v : V)
    {i j : I} (p : Reachable (OccurrenceEdge E S v) i j)
    (hi : S i v) (hj : S j v) :
    rows i ⟨v, hi⟩ = rows j ⟨v, hj⟩ := by
  induction p with
  | refl _ => rfl
  | step hab _ ih => exact (hedge hab.1 v hi hab.2.2).trans (ih hab.2.2 hj)

theorem agree_of_runningIntersection {S : I → Scope V}
    (rows : ∀ i, Assignment (S i) D) (E : I → I → Prop)
    (hRI : RunningIntersection E S)
    (hedge : ∀ ⦃i j⦄, E i j → Agree (rows i) (rows j)) :
    ∀ i j, Agree (rows i) (rows j) :=
  fun i j v hi hj => agree_along_occurrences rows E hedge v (hRI v i j hi hj) hi hj

def covered (S : I → Scope V) : Scope V := fun v => ∃ i, S i v

def restrictToScope (S : I → Scope V) (i : I) (x : Assignment (covered S) D) :
    Assignment (S i) D :=
  fun a => x ⟨a.1, ⟨i, a.2⟩⟩

def Solutions (S : I → Scope V) (R : Relations S D) (x : Assignment (covered S) D) : Prop :=
  ∀ i, R i (restrictToScope S i x)

theorem restrictions_agree (S : I → Scope V) (x : Assignment (covered S) D) (i j : I) :
    Agree (restrictToScope S i x) (restrictToScope S j x) :=
  fun _ _ _ => rfl

abbrev Owner (S : I → Scope V) := (v : {v : V // covered S v}) → {i : I // S i v.1}

def glueRows {S : I → Scope V} (owner : Owner S) (rows : ∀ i, Assignment (S i) D) :
    Assignment (covered S) D :=
  fun v => rows (owner v).1 ⟨v.1, (owner v).2⟩

theorem restrict_glueRows {S : I → Scope V} (owner : Owner S)
    (rows : ∀ i, Assignment (S i) D) (h : ∀ i j, Agree (rows i) (rows j)) (i : I) :
    restrictToScope S i (glueRows owner rows) = rows i :=
  funext fun a => h (owner ⟨a.1, ⟨i, a.2⟩⟩).1 i a.1 (owner ⟨a.1, ⟨i, a.2⟩⟩).2 a.2

def EdgeCompatible (E : I → I → Prop) (S : I → Scope V)
    (rows : ∀ i, Assignment (S i) D) : Prop :=
  ∀ ⦃i j⦄, E i j → Agree (rows i) (rows j)

/-- Constructive globalization (zero `Classical.choice` when an explicit `owner` is supplied). -/
theorem globalize_rows_with_owner {S : I → Scope V} (owner : Owner S)
    (E : I → I → Prop) (hRI : RunningIntersection E S)
    (rows : ∀ i, Assignment (S i) D) (hedge : EdgeCompatible E S rows) :
    ∃ x : Assignment (covered S) D, ∀ i, restrictToScope S i x = rows i :=
  ⟨glueRows owner rows,
   restrict_glueRows owner rows (agree_of_runningIntersection rows E hRI hedge)⟩

theorem globalize_rows {S : I → Scope V} (E : I → I → Prop) (hRI : RunningIntersection E S)
    (rows : ∀ i, Assignment (S i) D) (hedge : EdgeCompatible E S rows) :
    ∃ x : Assignment (covered S) D, ∀ i, restrictToScope S i x = rows i :=
  globalize_rows_with_owner (fun v => ⟨Classical.choose v.2, Classical.choose_spec v.2⟩)
    E hRI rows hedge

theorem globalize_rows_in_relations {S : I → Scope V} {R : Relations S D}
    (E : I → I → Prop) (hRI : RunningIntersection E S)
    (rows : ∀ i, Assignment (S i) D) (hrows : ∀ i, R i (rows i))
    (hedge : EdgeCompatible E S rows) :
    ∃ x, Solutions S R x ∧ ∀ i, restrictToScope S i x = rows i := by
  obtain ⟨x, hx⟩ := globalize_rows E hRI rows hedge
  exact ⟨x, fun i => by rw [hx i]; exact hrows i, hx⟩

theorem projection_sound {S : I → Scope V} (R : Relations S D) (i : I) (a : Assignment (S i) D) :
    (∃ x, Solutions S R x ∧ restrictToScope S i x = a) → R i a := by
  rintro ⟨x, hx, rfl⟩; exact hx i

def ExtendableAt {S : I → Scope V} (E : I → I → Prop) (R : Relations S D)
    (i : I) (a : Assignment (S i) D) : Prop :=
  ∃ rows : ∀ j, Assignment (S j) D,
    (∀ j, R j (rows j)) ∧ rows i = a ∧ EdgeCompatible E S rows

theorem projection_exact_iff_extendable {S : I → Scope V} {R : Relations S D}
    (E : I → I → Prop) (hRI : RunningIntersection E S) (i : I) :
    (∀ a, (∃ x, Solutions S R x ∧ restrictToScope S i x = a) ↔ R i a) ↔
      ∀ a, R i a → ExtendableAt E R i a := by
  constructor
  · intro hex a ha
    obtain ⟨x, hx, hroot⟩ := (hex a).mpr ha
    exact ⟨fun j => restrictToScope S j x, hx, hroot, fun _ _ _ => restrictions_agree S x _ _⟩
  · intro h a
    refine ⟨projection_sound R i a, fun ha => ?_⟩
    obtain ⟨rows, hrows, hroot, hedge⟩ := h a ha
    obtain ⟨x, hx, hres⟩ := globalize_rows_in_relations E hRI rows hrows hedge
    exact ⟨x, hx, by rw [hres i, hroot]⟩

theorem global_nonempty_iff_compatible_family {S : I → Scope V} {R : Relations S D}
    (E : I → I → Prop) (hRI : RunningIntersection E S) :
    (∃ x, Solutions S R x) ↔
      ∃ rows : ∀ i, Assignment (S i) D, (∀ i, R i (rows i)) ∧ EdgeCompatible E S rows :=
  ⟨fun ⟨x, hx⟩ => ⟨fun i => restrictToScope S i x, hx, fun _ _ _ => restrictions_agree S x _ _⟩,
   fun ⟨rows, hrows, hedge⟩ =>
     let ⟨x, hx, _⟩ := globalize_rows_in_relations E hRI rows hrows hedge
     ⟨x, hx⟩⟩

/-! ### Executable finite leaf extension over caller-supplied `candidates` -/

def firstSatisfying {α : Type} (p : α → Prop) [DecidablePred p] :
    List α → Option {a : α // p a}
  | [] => none
  | a :: xs => if h : p a then some ⟨a, h⟩ else firstSatisfying p xs

theorem firstSatisfying_complete {α : Type} (p : α → Prop) [DecidablePred p]
    {xs : List α} (h : ∃ a, a ∈ xs ∧ p a) :
    ∃ a, firstSatisfying p xs = some a := by
  induction xs with
  | nil => rcases h with ⟨_, ha, _⟩; cases ha
  | cons b xs ih =>
    by_cases hb : p b
    · exact ⟨⟨b, hb⟩, by simp [firstSatisfying, hb]⟩
    · rcases h with ⟨a, ha, hpa⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact False.elim (hb hpa)
      · obtain ⟨c, hc⟩ := ih ⟨a, ha', hpa⟩
        exact ⟨c, by simp [firstSatisfying, hb, hc]⟩

def finiteLeafExtension {A B : Scope V} [DecidablePred A]
    (a : Assignment A D) (M : Assignment B D → Prop) (candidates : List (Assignment B D))
    [DecidablePred (fun b => M b ∧ Agree a b)] :
    Option (Assignment (fun v => A v ∨ B v) D) :=
  (firstSatisfying (fun b => M b ∧ Agree a b) candidates).map (fun b => gluedAssignment a b.1)

theorem finiteLeafExtension_complete {A B : Scope V} [DecidablePred A]
    (L : Assignment A D → Prop) (M : Assignment B D → Prop)
    (a : Assignment A D) (candidates : List (Assignment B D))
    [DecidablePred (fun b => M b ∧ Agree a b)]
    (hproj : SameProjection L M) (ha : L a)
    (hcomplete : ∀ b, M b → b ∈ candidates) :
    ∃ x, finiteLeafExtension a M candidates = some x ∧
      restrictAssignment (fun _ h => Or.inl h) x = a ∧
      M (restrictAssignment (fun _ h => Or.inr h) x) := by
  obtain ⟨b, hb, hab⟩ := ((sameProjection_iff_matching L M).mp hproj).1 a ha
  obtain ⟨w, hw⟩ := firstSatisfying_complete (p := fun b => M b ∧ Agree a b)
    ⟨b, hcomplete b hb, hb, hab⟩
  refine ⟨gluedAssignment a w.1, by simp [finiteLeafExtension, hw],
    restrict_glued_left a w.1, ?_⟩
  rw [restrict_glued_right a w.1 w.2.2]
  exact w.2.1

end CoreSheaf

/-! ## 2. `005` Countermodels (`CM29` 3-cycle & missing Running Intersection) -/

theorem cycle_has_no_global_assignment :
    let R : Bool × Bool → Prop := fun p => p.1 ≠ p.2
    (∀ b : Bool, ∃ p, R p ∧ p.1 = b) ∧
    (∀ b : Bool, ∃ p, R p ∧ p.2 = b) ∧
    (¬ ∃ x y z : Bool, R (x, y) ∧ R (y, z) ∧ R (z, x)) := by
  refine ⟨fun b => ⟨(b, !b), by cases b <;> decide, rfl⟩,
          fun b => ⟨(!b, b), by cases b <;> decide, rfl⟩, ?_⟩
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  cases x <;> cases y <;> cases z <;> simp_all

inductive PathNode | left | middle | right
  deriving DecidableEq

def pathScope : PathNode → Scope Unit
  | .left => fun _ => True
  | .middle => fun _ => False
  | .right => fun _ => True

def pathRelation : (i : PathNode) → Assignment (pathScope i) Bool → Prop
  | .left => fun r => r ⟨(), trivial⟩ = false
  | .middle => fun _ => True
  | .right => fun r => r ⟨(), trivial⟩ = true

def PathEdge (i j : PathNode) : Prop :=
  (i = .left ∧ j = .middle) ∨ (i = .middle ∧ j = .left) ∨
  (i = .middle ∧ j = .right) ∨ (i = .right ∧ j = .middle)

theorem path_edge_nonempty_consistent_but_no_global :
    (∀ i : PathNode, ∃ r, pathRelation i r) ∧
    (∀ i j : PathNode, PathEdge i j → SameProjection (pathRelation i) (pathRelation j)) ∧
    (¬ ∃ f : Unit → Bool, ∀ i : PathNode, pathRelation i (fun x => f x.1)) := by
  have hNonempty : ∀ i : PathNode, ∃ r, pathRelation i r := fun i => by
    cases i with
    | left => exact ⟨fun _ => false, rfl⟩
    | middle => exact ⟨fun x => False.elim x.2, trivial⟩
    | right => exact ⟨fun _ => true, rfl⟩
  have hDisj : ∀ i j, PathEdge i j → DisjointScopes (pathScope i) (pathScope j) := by
    intro i j he _ hi hj
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact False.elim (by cases hi <;> cases hj)
  refine ⟨hNonempty,
    fun i j he => sameProjection_of_disjoint (hDisj i j he) (hNonempty i) (hNonempty j), ?_⟩
  rintro ⟨f, hf⟩
  have h0 : f () = false := hf .left
  have h1 : f () = true := hf .right
  rw [h0] at h1; cases h1

theorem path_running_intersection_fails : ¬ RunningIntersection PathEdge pathScope := by
  intro hRI
  have hp := hRI () .left .right trivial trivial
  cases hp with
  | step hab _ =>
    rcases hab.1 with ⟨_, hEq⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
    · subst hEq; exact hab.2.2
    · cases hEq
    · cases hEq
    · cases hEq

/-! ## 3. Multi-node acyclic globalization over arbitrary types (completing `005`) -/

inductive ScopeTree (V D : Type) : Type
  | node (scope : Scope V) (rel : (V → D) → Prop) (children : List (ScopeTree V D))

def ScopeTree.scope {V D : Type} : ScopeTree V D → Scope V
  | .node s _ _ => s

def ScopeTree.rel {V D : Type} : ScopeTree V D → (V → D) → Prop
  | .node _ r _ => r

def ScopeTree.children {V D : Type} : ScopeTree V D → List (ScopeTree V D)
  | .node _ _ cs => cs

def RespectsScope {V D : Type} : ScopeTree V D → Prop
  | .node scope rel children =>
    (∀ f g : V → D, (∀ v, scope v → f v = g v) → (rel f ↔ rel g)) ∧
    ∀ ch ∈ children, RespectsScope ch

mutual
inductive TreeSubtreeVars {V D : Type} : ScopeTree V D → V → Prop
  | here {scope : Scope V} {rel : (V → D) → Prop} {cs : List (ScopeTree V D)}
      {v : V} (hv : scope v) : TreeSubtreeVars (.node scope rel cs) v
  | child {scope : Scope V} {rel : (V → D) → Prop} {cs : List (ScopeTree V D)}
      {ch : ScopeTree V D} {v : V} (hch : ch ∈ cs) (hv : TreeSubtreeVars ch v) :
      TreeSubtreeVars (.node scope rel cs) v
end

def TreeHasRIP {V D : Type} : ScopeTree V D → Prop
  | .node scope _ children =>
    (∀ i j (hi : i < children.length) (hj : j < children.length),
      i ≠ j → ∀ v, TreeSubtreeVars children[i] v → TreeSubtreeVars children[j] v → scope v) ∧
    (∀ ch ∈ children, ∀ v, scope v → TreeSubtreeVars ch v → ch.scope v) ∧
    (∀ ch ∈ children, TreeHasRIP ch)

def TreeEdgeSameProj {V D : Type} : ScopeTree V D → Prop
  | .node scope rel children =>
    (∀ f, rel f → ∀ ch ∈ children,
      ∃ g, ch.rel g ∧ ∀ v, scope v → ch.scope v → f v = g v) ∧
    (∀ ch ∈ children, TreeEdgeSameProj ch)

def AllNodesValid {V D : Type} (t : ScopeTree V D) (g : V → D) : Prop :=
  match t with
  | .node _ rel children => rel g ∧ ∀ ch ∈ children, AllNodesValid ch g

private theorem allNodesValid_congr {V D : Type} (t : ScopeTree V D)
    (hResp : RespectsScope t) {f g : V → D}
    (heq : ∀ v, TreeSubtreeVars t v → f v = g v) :
    AllNodesValid t f ↔ AllNodesValid t g := by
  cases t with
  | node scope rel children =>
    unfold RespectsScope at hResp
    unfold AllNodesValid
    have hhere : rel f ↔ rel g := hResp.1 f g (fun v hv => heq v (TreeSubtreeVars.here hv))
    have hch : ∀ ch ∈ children, AllNodesValid ch f ↔ AllNodesValid ch g :=
      fun ch hmem => allNodesValid_congr ch (hResp.2 ch hmem)
        (fun v hv => heq v (TreeSubtreeVars.child hmem hv))
    exact ⟨fun ⟨hf, hfc⟩ => ⟨hhere.mp hf, fun ch hm => (hch ch hm).mp (hfc ch hm)⟩,
           fun ⟨hg, hgc⟩ => ⟨hhere.mpr hg, fun ch hm => (hch ch hm).mpr (hgc ch hm)⟩⟩
termination_by sizeOf t

private def mergeScope {V D : Type} (s : Scope V) [DecidablePred s] (childVal baseVal : V → D) :
    V → D :=
  fun v => if s v then childVal v else baseVal v

private def TreeSiblingIso {V D : Type} (parentScope : Scope V) : List (ScopeTree V D) → Prop
  | [] => True
  | c :: rest =>
    (∀ ch ∈ rest, ∀ v, TreeSubtreeVars c v → TreeSubtreeVars ch v → parentScope v) ∧
    TreeSiblingIso parentScope rest

private theorem rip_to_siblingIso {V D : Type} (scope : Scope V) (cs : List (ScopeTree V D))
    (h : ∀ i j (hi : i < cs.length) (hj : j < cs.length),
      i ≠ j → ∀ v, TreeSubtreeVars cs[i] v → TreeSubtreeVars cs[j] v → scope v) :
    TreeSiblingIso scope cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    unfold TreeSiblingIso
    refine ⟨fun ch hch v hvc hvch => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hch
      exact h 0 (j + 1) (by simp) (by simp; omega) (by omega) v hvc hvch
    · exact ih fun i j hi hj hne v hvi hvj =>
        h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) v hvi hvj

mutual
/-- Multi-node acyclic globalization theorem (completing `005` over arbitrary `V, D`):
    every valid root row extends to a global assignment satisfying every node in the tree. -/
theorem scopeTree_projection_exact {V D : Type} (t : ScopeTree V D)
    (hResp : RespectsScope t) (hRIP : TreeHasRIP t) (hEdge : TreeEdgeSameProj t)
    {a : V → D} (ha : t.rel a) :
    ∃ g : V → D, (∀ v, t.scope v → g v = a v) ∧ AllNodesValid t g := by
  cases t with
  | node scope rel children =>
    unfold RespectsScope at hResp
    unfold TreeHasRIP at hRIP
    unfold TreeEdgeSameProj at hEdge
    obtain ⟨hR, hRC⟩ := hResp
    obtain ⟨hPair, hDown, hRIPC⟩ := hRIP
    obtain ⟨hMatch, hEdgeC⟩ := hEdge
    obtain ⟨g, hPres, hChildVal⟩ :=
      scopeTreeChildren_extend scope children a
        hRC (rip_to_siblingIso scope children hPair) hDown hRIPC
        (fun ch hm => hMatch a ha ch hm) hEdgeC
    have hRelG : rel g := (hR a g (fun v hv => (hPres v (Or.inl hv)).symm)).mp ha
    exact ⟨g, fun v hv => hPres v (Or.inl hv), by unfold AllNodesValid; exact ⟨hRelG, hChildVal⟩⟩
termination_by sizeOf t

private theorem scopeTreeChildren_extend {V D : Type} (scope : Scope V)
    (children : List (ScopeTree V D)) (base : V → D)
    (hRC : ∀ ch ∈ children, RespectsScope ch)
    (hIso : TreeSiblingIso scope children)
    (hDown : ∀ ch ∈ children, ∀ v, scope v → TreeSubtreeVars ch v → ch.scope v)
    (hRIPC : ∀ ch ∈ children, TreeHasRIP ch)
    (hMatch : ∀ ch ∈ children, ∃ gc, ch.rel gc ∧ ∀ v, scope v → ch.scope v → base v = gc v)
    (hEdgeC : ∀ ch ∈ children, TreeEdgeSameProj ch) :
    ∃ g : V → D,
      (∀ v, (scope v ∨ ∀ ch ∈ children, ¬ TreeSubtreeVars ch v) → g v = base v) ∧
      (∀ ch ∈ children, AllNodesValid ch g) := by
  cases children with
  | nil =>
    exact ⟨base, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons ch rest =>
    unfold TreeSiblingIso at hIso
    have hIsoHead : ∀ r ∈ rest, ∀ v, TreeSubtreeVars ch v → TreeSubtreeVars r v → scope v :=
      hIso.1
    have hIsoTail : TreeSiblingIso scope rest := hIso.2
    obtain ⟨gRest, hPresRest, hValidRest⟩ :=
      scopeTreeChildren_extend scope rest base
        (fun r hr => hRC r (List.mem_cons_of_mem _ hr))
        hIsoTail
        (fun r hr => hDown r (List.mem_cons_of_mem _ hr))
        (fun r hr => hRIPC r (List.mem_cons_of_mem _ hr))
        (fun r hr => hMatch r (List.mem_cons_of_mem _ hr))
        (fun r hr => hEdgeC r (List.mem_cons_of_mem _ hr))
    obtain ⟨gc, hgcRel, hgcMatch⟩ := hMatch ch (List.mem_cons_self ..)
    obtain ⟨gCh, hChAgree, hChValid⟩ :=
      scopeTree_projection_exact ch
        (hRC ch (List.mem_cons_self ..))
        (hRIPC ch (List.mem_cons_self ..))
        (hEdgeC ch (List.mem_cons_self ..))
        hgcRel
    letI : DecidablePred (TreeSubtreeVars ch) := fun v => Classical.propDecidable _
    let g : V → D := mergeScope (TreeSubtreeVars ch) gCh gRest
    refine ⟨g, ?_, ?_⟩
    · intro v hv
      rcases hv with hvS | hvNone
      · by_cases hvCh : TreeSubtreeVars ch v
        · dsimp only [g, mergeScope]
          rw [ite_eq_left hvCh]
          have hvChS : ch.scope v := hDown ch (List.mem_cons_self ..) v hvS hvCh
          rw [hChAgree v hvChS, ← hgcMatch v hvS hvChS]
        · dsimp only [g, mergeScope]
          rw [ite_eq_right hvCh]
          exact hPresRest v (Or.inl hvS)
      · have hvCh : ¬ TreeSubtreeVars ch v := hvNone ch (List.mem_cons_self ..)
        dsimp only [g, mergeScope]
        rw [ite_eq_right hvCh]
        exact hPresRest v (Or.inr fun r hr => hvNone r (List.mem_cons_of_mem _ hr))
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact (allNodesValid_congr c (hRC c (List.mem_cons_self ..))
          (fun v hv => by dsimp only [g, mergeScope]; rw [ite_eq_left hv])).mpr hChValid
      · refine (allNodesValid_congr c (hRC c (List.mem_cons_of_mem _ hrest)) ?_).mpr
          (hValidRest c hrest)
        intro v hvC
        by_cases hvCh : TreeSubtreeVars ch v
        · have hvS : scope v := hIsoHead c hrest v hvCh hvC
          have hvChS : ch.scope v := hDown ch (List.mem_cons_self ..) v hvS hvCh
          dsimp only [g, mergeScope]
          rw [ite_eq_left hvCh, hChAgree v hvChS, ← hgcMatch v hvS hvChS, ← hPresRest v (Or.inl hvS)]
        · dsimp only [g, mergeScope]
          rw [ite_eq_right hvCh]
termination_by sizeOf children
end

theorem scopeTree_global_nonempty_iff {V D : Type} (t : ScopeTree V D)
    (hResp : RespectsScope t) (hRIP : TreeHasRIP t) (hEdge : TreeEdgeSameProj t) :
    (∃ g : V → D, AllNodesValid t g) ↔ (∃ a : V → D, t.rel a) := by
  constructor
  · rintro ⟨g, hg⟩
    cases t with
    | node _ _ _ => unfold AllNodesValid at hg; exact ⟨g, hg.1⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, _, hg⟩ := scopeTree_projection_exact t hResp hRIP hEdge ha
    exact ⟨g, hg⟩

/-- Infinite-domain (`D = Nat`) 3-node chain witness: `x < y` and `y < z`
    globalize cleanly from root `(x=0, y=1)` to `(x=0, y=1, z=2)`. -/
theorem scopeTree_nat_chain_witness :
    let tLeaf : ScopeTree (Fin 3) Nat :=
      .node (fun v => v.val = 1 ∨ v.val = 2) (fun f => f ⟨1, by omega⟩ < f ⟨2, by omega⟩) []
    let tRoot : ScopeTree (Fin 3) Nat :=
      .node (fun v => v.val = 0 ∨ v.val = 1) (fun f => f ⟨0, by omega⟩ < f ⟨1, by omega⟩) [tLeaf]
    ∃ g : Fin 3 → Nat, AllNodesValid tRoot g := by
  intro tLeaf tRoot
  have hResp : RespectsScope tRoot := by
    unfold RespectsScope
    refine ⟨fun f g h => ?_, fun ch hc => ?_⟩
    · have h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩ := h ⟨0, by omega⟩ (Or.inl rfl)
      have h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩ := h ⟨1, by omega⟩ (Or.inr rfl)
      exact ⟨fun hlt => by dsimp only at hlt ⊢; rwa [← h0, ← h1],
             fun hlt => by dsimp only at hlt ⊢; rwa [h0, h1]⟩
    · have hEq : ch = tLeaf := List.mem_singleton.mp hc
      subst hEq
      unfold RespectsScope
      refine ⟨fun f g h => ?_, fun _ h => by cases h⟩
      have h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩ := h ⟨1, by omega⟩ (Or.inl rfl)
      have h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩ := h ⟨2, by omega⟩ (Or.inr rfl)
      exact ⟨fun hlt => by dsimp only at hlt ⊢; rwa [← h1, ← h2],
             fun hlt => by dsimp only at hlt ⊢; rwa [h1, h2]⟩
  have hRIP : TreeHasRIP tRoot := by
    unfold TreeHasRIP
    refine ⟨fun i j hi hj hne => by simp at hi hj; omega, fun ch hc v hvS hvC => ?_, fun ch hc => ?_⟩
    · have hEq : ch = tLeaf := List.mem_singleton.mp hc; subst hEq
      dsimp only [tLeaf] at hvC
      cases hvC with
      | here h => exact h
      | child hm _ => cases hm
    · have hEq : ch = tLeaf := List.mem_singleton.mp hc; subst hEq
      unfold TreeHasRIP
      exact ⟨fun _ _ hi => by simp at hi, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hEdge : TreeEdgeSameProj tRoot := by
    unfold TreeEdgeSameProj
    refine ⟨fun f _ ch hc => ?_, fun ch hc => ?_⟩
    · have hEq : ch = tLeaf := List.mem_singleton.mp hc; subst hEq
      refine ⟨fun v => if v.val = 2 then f ⟨1, by omega⟩ + 1 else f ⟨1, by omega⟩, ?_, ?_⟩
      · change f ⟨1, by omega⟩ < f ⟨1, by omega⟩ + 1; omega
      · intro v hv1 hv2
        rcases hv1 with h0 | h1 <;> rcases hv2 with h1' | h2 <;> try omega
        have hvEq : v = ⟨1, by omega⟩ := Fin.ext h1
        rw [hvEq]; simp
    · have hEq : ch = tLeaf := List.mem_singleton.mp hc; subst hEq
      unfold TreeEdgeSameProj
      exact ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩
  have ha : tRoot.rel (fun v => v.val) := by change 0 < 1; omega
  obtain ⟨g, _, hg⟩ := scopeTree_projection_exact tRoot hResp hRIP hEdge ha
  exact ⟨g, hg⟩

/-! ## 4. Bridge to `AnomalonV000.TreewidthGluing.TDNode` -/

def tdNodeToScopeTree {n : Nat} {Val : Type} : TDNode n Val → ScopeTree (Fin n) Val
  | .node bag sols children =>
    .node (fun v => v ∈ bag)
          (fun g => ∃ s ∈ sols, agreeOn bag g s)
          (children.map tdNodeToScopeTree)

theorem allBagsValid_iff_allNodesValid {n : Nat} {Val : Type} (t : TDNode n Val) (g : Fin n → Val) :
    AllBagsValid t g ↔ AllNodesValid (tdNodeToScopeTree t) g := by
  cases t with
  | node bag sols children =>
    unfold AllBagsValid tdNodeToScopeTree AllNodesValid
    constructor
    · rintro ⟨hbag, hch⟩
      refine ⟨hbag, fun c hc => ?_⟩
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact (allBagsValid_iff_allNodesValid c0 g).mp (hch c0 hc0)
    · rintro ⟨hbag, hch⟩
      refine ⟨hbag, fun c0 hc0 =>
        (allBagsValid_iff_allNodesValid c0 g).mpr (hch _ (List.mem_map.mpr ⟨c0, hc0, rfl⟩))⟩

private theorem treeSubtreeVars_td_aux {n : Nat} {Val : Type} (s : ScopeTree (Fin n) Val)
    (v : Fin n) (h : TreeSubtreeVars s v) :
    ∀ t : TDNode n Val, s = tdNodeToScopeTree t → SubtreeVars t v := by
  induction h with
  | here hv =>
    intro t ht
    cases t with
    | node bag sols children =>
      unfold tdNodeToScopeTree at ht
      cases ht
      exact SubtreeVars.here hv
  | child hm _ ih =>
    intro t ht
    cases t with
    | node bag sols children =>
      unfold tdNodeToScopeTree at ht
      cases ht
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hm
      exact SubtreeVars.child hc0 (ih c0 rfl)

theorem treeSubtreeVars_td_iff {n : Nat} {Val : Type} (t : TDNode n Val) (v : Fin n) :
    TreeSubtreeVars (tdNodeToScopeTree t) v ↔ SubtreeVars t v := by
  constructor
  · intro h; exact treeSubtreeVars_td_aux _ v h t rfl
  · intro h
    induction h with
    | here hv =>
      unfold tdNodeToScopeTree
      exact TreeSubtreeVars.here hv
    | child hm _ ih =>
      unfold tdNodeToScopeTree
      exact TreeSubtreeVars.child (List.mem_map.mpr ⟨_, hm, rfl⟩) ih

theorem hasRIP_implies_treeHasRIP {n : Nat} {Val : Type} (t : TDNode n Val) (h : HasRIP t) :
    TreeHasRIP (tdNodeToScopeTree t) := by
  cases t with
  | node bag sols children =>
    unfold HasRIP at h
    unfold tdNodeToScopeTree TreeHasRIP
    obtain ⟨hPair, hDown, hC⟩ := h
    refine ⟨fun i j hi hj hne v hvi hvj => ?_, fun c hc v hvB hvC => ?_, fun c hc => ?_⟩
    · simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hvi hvj
      exact hPair i j hi hj hne v
        ((treeSubtreeVars_td_iff children[i] v).mp hvi)
        ((treeSubtreeVars_td_iff children[j] v).mp hvj)
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      have hsub := hDown c0 hc0 v hvB ((treeSubtreeVars_td_iff c0 v).mp hvC)
      have hsc : ∀ (c : TDNode n Val), v ∈ c.bag → (tdNodeToScopeTree c).scope v := by
        intro c hc'; cases c; simpa [tdNodeToScopeTree, ScopeTree.scope, TDNode.bag] using hc'
      exact hsc c0 hsub
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact hasRIP_implies_treeHasRIP c0 (hC c0 hc0)

end AnomalonV000.GeneralGlobalization
