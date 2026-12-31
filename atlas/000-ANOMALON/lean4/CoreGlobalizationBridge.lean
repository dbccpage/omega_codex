import AcyclicGlobalization
import GeneralGlobalization

set_option autoImplicit false

/-!
# The two acyclic globalization developments, joined

AuthorityEffect: None.

`GeneralGlobalization.lean` states relational gluing without Mathlib, with scopes `V → Prop` and
relations as predicates. `AcyclicGlobalization.lean` (namespace `LGGR`) states it with scopes
`Set V` and relations as sets. This file proves how the definitions correspond and derives the
`LGGR` theorems from the core ones. The core theorem occurs in each derivation.

How the definitions correspond:

* equal by definition: `Assignment`, `Relations`, `Agree`, `DisjointScopes`, `overlapLeft`,
  `overlapRight`, `covered`, `restrictToScope`, `Solutions`, `restrictAssignment`,
  `TwoSolutions`, `OccurrenceEdge`, `EdgeCompatible`, `Owner`, `glueRows`, `ExtendableAt`;
* proved equivalent or equal: `SameProjection` (a pointwise `↔` against an equality of images),
  `Reachable` and hence `RunningIntersection` (two inductive types), `gluedAssignment` (the `LGGR`
  one takes an agreement proof and chooses decidability classically, the core one takes a
  `DecidablePred`), `firstSatisfying`, `finiteLeafExtension`, and the path countermodel (two
  three-point node types; singleton rows against predicates).

Terms. The core theorems are stated for `I V D : Type`, so every result here is for types in the
lowest universe. The `LGGR` theorems are universe polymorphic. Those larger universes are not
reached from the core; there `AcyclicGlobalization.lean` keeps its own proofs.

Not covered. The core `ScopeTree` theorems and `globalize_rows_with_owner` have no `LGGR`
theorem to derive. These `LGGR` theorems are not derived here: `mem_allAssignments`,
`cycle_adjacent_projections_agree`, `path_scopes_finite`,
`path_edge_disjoint_scopes`, the four path edge facts (`left_middle_edge` and the others),
`path_graph_connected`, `path_edge_irreflexive`, `path_left_has_no_occurrence_edge` and
`no_reachable_of_no_outgoing`.
-/

namespace CoreGlobalizationBridge

namespace G
export AnomalonV000.GeneralGlobalization (Assignment Relations Agree agree_symm DisjointScopes
  agree_of_disjoint overlapLeft overlapRight agree_iff_overlap_eq SameProjection
  sameProjection_iff_matching sameProjection_symm sameProjection_of_disjoint restrictAssignment
  gluedAssignment restrict_glued_left restrict_glued_right TwoSolutions extend_two_scope_root
  extend_two_scope_leaf two_scope_global_nonempty_iff leaf_gluing Reachable OccurrenceEdge
  RunningIntersection agree_of_runningIntersection covered restrictToScope Solutions
  restrictions_agree Owner glueRows restrict_glueRows EdgeCompatible globalize_rows
  globalize_rows_with_owner globalize_rows_in_relations projection_sound ExtendableAt
  projection_exact_iff_extendable global_nonempty_iff_compatible_family firstSatisfying
  firstSatisfying_complete finiteLeafExtension finiteLeafExtension_complete
  cycle_has_no_global_assignment PathNode pathScope pathRelation PathEdge
  path_edge_nonempty_consistent_but_no_global path_running_intersection_fails)
end G

variable {I V D : Type}

/-! ## Definitions -/

theorem assignment_eq (A : Set V) : LGGR.Assignment A D = G.Assignment A D := rfl

theorem relations_eq (S : I → Set V) : LGGR.Relations S D = G.Relations S D := rfl

theorem agree_iff {A B : Set V} (a : LGGR.Assignment A D) (b : LGGR.Assignment B D) :
    LGGR.Agree a b ↔ G.Agree (A := A) (B := B) a b := Iff.rfl

theorem sameProjection_iff {A B : Set V} (L : Set (LGGR.Assignment A D))
    (M : Set (LGGR.Assignment B D)) :
    LGGR.SameProjection L M ↔ G.SameProjection (A := A) (B := B) L M :=
  Set.ext_iff

theorem reachable_map {α β : Type} {E : α → α → Prop} {F : β → β → Prop} (f : α → β)
    (hf : ∀ a b, E a b → F (f a) (f b)) {a b : α} (p : LGGR.Reachable E a b) :
    G.Reachable F (f a) (f b) := by
  induction p with
  | refl a => exact .refl _
  | step hab _ ih => exact .step (hf _ _ hab) ih

theorem reachable_iff {α : Type} (E : α → α → Prop) (a b : α) :
    LGGR.Reachable E a b ↔ G.Reachable E a b := by
  constructor
  · exact reachable_map id fun _ _ h => h
  · intro p
    induction p with
    | refl a => exact .refl _
    | step hab _ ih => exact .step hab ih

theorem runningIntersection_iff (E : I → I → Prop) (S : I → Set V) :
    LGGR.RunningIntersection E S ↔ G.RunningIntersection E S :=
  forall_congr' fun _ => forall_congr' fun i => forall_congr' fun j =>
    imp_congr Iff.rfl (imp_congr Iff.rfl (reachable_iff _ i j))

theorem solutions_eq (S : I → Set V) (R : LGGR.Relations S D) :
    LGGR.Solutions S R = {x | G.Solutions S R x} := rfl

theorem gluedAssignment_eq {A B : Set V} [DecidablePred (fun x => x ∈ A)]
    (a : LGGR.Assignment A D) (b : LGGR.Assignment B D) (h : LGGR.Agree a b) :
    LGGR.gluedAssignment a b h =
      G.gluedAssignment (A := fun x => x ∈ A) (B := fun x => x ∈ B) a b := by
  funext x
  unfold LGGR.gluedAssignment G.gluedAssignment
  by_cases hx : x.1 ∈ A
  · rw [dite_eq_left hx, dite_eq_left hx]
  · rw [dite_eq_right hx, dite_eq_right hx]

/-! ## Agreement, projection and two-scope gluing -/

theorem agree_symm_from_core {A B : Set V} {a : LGGR.Assignment A D} {b : LGGR.Assignment B D}
    (h : LGGR.Agree a b) : LGGR.Agree b a :=
  G.agree_symm (A := A) (B := B) h

theorem agree_of_disjoint_from_core {A B : Set V} {a : LGGR.Assignment A D}
    {b : LGGR.Assignment B D} (h : LGGR.DisjointScopes A B) : LGGR.Agree a b :=
  G.agree_of_disjoint (A := A) (B := B) h

theorem agree_iff_overlap_eq_from_core {A B : Set V} (a : LGGR.Assignment A D)
    (b : LGGR.Assignment B D) :
    LGGR.Agree a b ↔ LGGR.overlapLeft (B := B) a = LGGR.overlapRight (A := A) b :=
  G.agree_iff_overlap_eq (A := A) (B := B) a b

theorem sameProjection_iff_matching_from_core {A B : Set V}
    (L : Set (LGGR.Assignment A D)) (M : Set (LGGR.Assignment B D)) :
    LGGR.SameProjection L M ↔
      (∀ a ∈ L, ∃ b ∈ M, LGGR.Agree a b) ∧ (∀ b ∈ M, ∃ a ∈ L, LGGR.Agree a b) :=
  (sameProjection_iff L M).trans (G.sameProjection_iff_matching (A := A) (B := B) L M)

theorem sameProjection_symm_from_core {A B : Set V}
    (L : Set (LGGR.Assignment A D)) (M : Set (LGGR.Assignment B D))
    (h : LGGR.SameProjection L M) : LGGR.SameProjection M L :=
  (sameProjection_iff M L).2 (G.sameProjection_symm ((sameProjection_iff L M).1 h))

theorem sameProjection_of_disjoint_from_core {A B : Set V}
    (L : Set (LGGR.Assignment A D)) (M : Set (LGGR.Assignment B D))
    (hdisj : LGGR.DisjointScopes A B) (hL : L.Nonempty) (hM : M.Nonempty) :
    LGGR.SameProjection L M :=
  (sameProjection_iff L M).2 (G.sameProjection_of_disjoint (A := A) (B := B) hdisj hL hM)

theorem restrict_glued_left_from_core {A B : Set V} (a : LGGR.Assignment A D)
    (b : LGGR.Assignment B D) (h : LGGR.Agree a b) :
    LGGR.restrictAssignment (LGGR.leftInclusion A B) (LGGR.gluedAssignment a b h) = a := by
  classical
  rw [gluedAssignment_eq]
  exact G.restrict_glued_left (A := fun x => x ∈ A) (B := fun x => x ∈ B) a b

theorem restrict_glued_right_from_core {A B : Set V} (a : LGGR.Assignment A D)
    (b : LGGR.Assignment B D) (h : LGGR.Agree a b) :
    LGGR.restrictAssignment (LGGR.rightInclusion A B) (LGGR.gluedAssignment a b h) = b := by
  classical
  rw [gluedAssignment_eq]
  exact G.restrict_glued_right (A := fun x => x ∈ A) (B := fun x => x ∈ B) a b h

theorem extend_two_scope_root_from_core {A B : Set V} (L : Set (LGGR.Assignment A D))
    (M : Set (LGGR.Assignment B D)) (h : LGGR.SameProjection L M)
    {a : LGGR.Assignment A D} (ha : a ∈ L) :
    ∃ x ∈ LGGR.TwoSolutions L M,
      LGGR.restrictAssignment (LGGR.leftInclusion A B) x = a := by
  classical
  exact G.extend_two_scope_root (A := fun x => x ∈ A) (B := fun x => x ∈ B) (L := L) (M := M)
    ((sameProjection_iff L M).1 h) ha

theorem extend_two_scope_leaf_from_core {A B : Set V} (L : Set (LGGR.Assignment A D))
    (M : Set (LGGR.Assignment B D)) (h : LGGR.SameProjection L M)
    {b : LGGR.Assignment B D} (hb : b ∈ M) :
    ∃ x ∈ LGGR.TwoSolutions L M,
      LGGR.restrictAssignment (LGGR.rightInclusion A B) x = b := by
  classical
  exact G.extend_two_scope_leaf (A := fun x => x ∈ A) (B := fun x => x ∈ B) (L := L) (M := M)
    ((sameProjection_iff L M).1 h) hb

theorem two_scope_left_projection_from_core {A B : Set V} (L : Set (LGGR.Assignment A D))
    (M : Set (LGGR.Assignment B D)) (h : LGGR.SameProjection L M) :
    LGGR.restrictAssignment (LGGR.leftInclusion A B) '' LGGR.TwoSolutions L M = L := by
  apply Set.ext
  intro a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · exact fun ha => extend_two_scope_root_from_core L M h ha

theorem two_scope_right_projection_from_core {A B : Set V} (L : Set (LGGR.Assignment A D))
    (M : Set (LGGR.Assignment B D)) (h : LGGR.SameProjection L M) :
    LGGR.restrictAssignment (LGGR.rightInclusion A B) '' LGGR.TwoSolutions L M = M := by
  apply Set.ext
  intro b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · exact fun hb => extend_two_scope_leaf_from_core L M h hb

theorem two_scope_global_nonempty_iff_from_core {A B : Set V}
    (L : Set (LGGR.Assignment A D)) (M : Set (LGGR.Assignment B D))
    (h : LGGR.SameProjection L M) :
    (LGGR.TwoSolutions L M).Nonempty ↔ L.Nonempty ∧ M.Nonempty := by
  classical
  exact G.two_scope_global_nonempty_iff (A := fun x => x ∈ A) (B := fun x => x ∈ B) (L := L) (M := M)
    ((sameProjection_iff L M).1 h)

theorem leaf_gluing_from_core {U P B : Set V}
    (parentRelation : Set (LGGR.Assignment P D)) (leafRelation : Set (LGGR.Assignment B D))
    (OldValid : LGGR.Assignment U D → Prop) (old : LGGR.Assignment U D)
    (hold : OldValid old) (hPU : P ⊆ U)
    (hRI : ∀ x, x ∈ U → x ∈ B → x ∈ P)
    (hParent : LGGR.restrictAssignment hPU old ∈ parentRelation)
    (hproj : LGGR.SameProjection parentRelation leafRelation) :
    ∃ x : LGGR.Assignment (U ∪ B) D,
      OldValid (LGGR.restrictAssignment (LGGR.leftInclusion U B) x) ∧
      LGGR.restrictAssignment (LGGR.rightInclusion U B) x ∈ leafRelation := by
  classical
  exact G.leaf_gluing (U := fun x => x ∈ U) (P := fun x => x ∈ P) (B := fun x => x ∈ B) parentRelation leafRelation OldValid old hold
    hPU hRI hParent ((sameProjection_iff _ _).1 hproj)

/-! ## Arbitrary index families -/

theorem agree_of_runningIntersection_from_core {S : I → Set V}
    (rows : ∀ i, LGGR.Assignment (S i) D) (E : I → I → Prop)
    (hRI : LGGR.RunningIntersection E S)
    (edgeAgreement : ∀ ⦃i j⦄, E i j → LGGR.Agree (rows i) (rows j)) :
    ∀ i j, LGGR.Agree (rows i) (rows j) :=
  G.agree_of_runningIntersection (S := S) rows E ((runningIntersection_iff E S).1 hRI)
    edgeAgreement

theorem restrictions_agree_from_core (S : I → Set V)
    (x : LGGR.Assignment (LGGR.covered S) D) (i j : I) :
    LGGR.Agree (LGGR.restrictToScope S i x) (LGGR.restrictToScope S j x) :=
  G.restrictions_agree S x i j

theorem restrict_glueRows_from_core {S : I → Set V} (owner : LGGR.Owner S)
    (rows : ∀ i, LGGR.Assignment (S i) D)
    (h : ∀ i j, LGGR.Agree (rows i) (rows j)) (i : I) :
    LGGR.restrictToScope S i (LGGR.glueRows owner rows) = rows i :=
  G.restrict_glueRows (S := S) owner rows h i

theorem globalize_rows_from_core {S : I → Set V} (E : I → I → Prop)
    (hRI : LGGR.RunningIntersection E S) (rows : ∀ i, LGGR.Assignment (S i) D)
    (hedge : LGGR.EdgeCompatible E S rows) :
    ∃ x : LGGR.Assignment (LGGR.covered S) D, ∀ i, LGGR.restrictToScope S i x = rows i :=
  G.globalize_rows (S := S) E ((runningIntersection_iff E S).1 hRI) rows hedge

theorem globalize_rows_in_relations_from_core {S : I → Set V} {R : LGGR.Relations S D}
    (E : I → I → Prop) (hRI : LGGR.RunningIntersection E S)
    (rows : ∀ i, LGGR.Assignment (S i) D) (hrows : ∀ i, rows i ∈ R i)
    (hedge : LGGR.EdgeCompatible E S rows) :
    ∃ x ∈ LGGR.Solutions S R, ∀ i, LGGR.restrictToScope S i x = rows i :=
  G.globalize_rows_in_relations (S := S) (R := R) E ((runningIntersection_iff E S).1 hRI)
    rows hrows hedge

theorem projection_sound_from_core {S : I → Set V} (R : LGGR.Relations S D) (i : I) :
    LGGR.restrictToScope S i '' LGGR.Solutions S R ⊆ R i :=
  fun a h => G.projection_sound (S := S) R i a h

theorem projection_exact_iff_extendable_from_core {S : I → Set V} {R : LGGR.Relations S D}
    (E : I → I → Prop) (hRI : LGGR.RunningIntersection E S) (i : I) :
    LGGR.restrictToScope S i '' LGGR.Solutions S R = R i ↔
      ∀ a, a ∈ R i → LGGR.ExtendableAt E R i a :=
  Set.ext_iff.trans
    (G.projection_exact_iff_extendable (S := S) (R := R) E
      ((runningIntersection_iff E S).1 hRI) i)

theorem global_nonempty_iff_compatible_family_from_core {S : I → Set V}
    {R : LGGR.Relations S D} (E : I → I → Prop) (hRI : LGGR.RunningIntersection E S) :
    (LGGR.Solutions S R).Nonempty ↔
      ∃ rows : ∀ i, LGGR.Assignment (S i) D,
        (∀ i, rows i ∈ R i) ∧ LGGR.EdgeCompatible E S rows :=
  G.global_nonempty_iff_compatible_family (S := S) (R := R) E
    ((runningIntersection_iff E S).1 hRI)

/-! ## Search over a supplied list of rows -/

theorem firstSatisfying_eq {α : Type} (P : α → Prop) [DecidablePred P] (xs : List α) :
    LGGR.firstSatisfying P xs = G.firstSatisfying P xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [LGGR.firstSatisfying, G.firstSatisfying, ih]

theorem firstSatisfying_complete_from_core {α : Type} (P : α → Prop) [DecidablePred P]
    {xs : List α} (h : ∃ a, a ∈ xs ∧ P a) :
    ∃ a, LGGR.firstSatisfying P xs = some a := by
  rw [firstSatisfying_eq]
  exact G.firstSatisfying_complete P h

theorem finiteLeafExtension_eq {A B : Set V} [DecidablePred (fun x => x ∈ A)]
    (a : LGGR.Assignment A D) (M : Set (LGGR.Assignment B D))
    (candidates : List (LGGR.Assignment B D))
    [inst : DecidablePred (fun b => b ∈ M ∧ LGGR.Agree a b)] :
    letI : DecidablePred
        (fun b => M b ∧ G.Agree (A := fun x => x ∈ A) (B := fun x => x ∈ B) a b) := inst
    LGGR.finiteLeafExtension a M candidates =
      G.finiteLeafExtension (A := fun x => x ∈ A) (B := fun x => x ∈ B) a M candidates := by
  unfold LGGR.finiteLeafExtension G.finiteLeafExtension
  rw [firstSatisfying_eq]
  exact congrArg (fun f => Option.map f _)
    (funext fun b => gluedAssignment_eq a b.1 b.2.2)

theorem finiteLeafExtension_complete_from_core {A B : Set V}
    (L : Set (LGGR.Assignment A D)) (M : Set (LGGR.Assignment B D))
    (a : LGGR.Assignment A D) (candidates : List (LGGR.Assignment B D))
    [inst : DecidablePred (fun b => b ∈ M ∧ LGGR.Agree a b)]
    (hproj : LGGR.SameProjection L M) (ha : a ∈ L)
    (hcomplete : ∀ b, b ∈ M → b ∈ candidates) :
    ∃ x, LGGR.finiteLeafExtension a M candidates = some x ∧
      LGGR.restrictAssignment (LGGR.leftInclusion A B) x = a ∧
      LGGR.restrictAssignment (LGGR.rightInclusion A B) x ∈ M := by
  classical
  let _ : DecidablePred
      (fun b => M b ∧ G.Agree (A := fun x => x ∈ A) (B := fun x => x ∈ B) a b) := inst
  rw [finiteLeafExtension_eq]
  exact G.finiteLeafExtension_complete (A := fun x => x ∈ A) (B := fun x => x ∈ B) L M a candidates
    ((sameProjection_iff L M).1 hproj) ha hcomplete

/-! ## The three-cycle -/

theorem cycle_has_no_global_assignment_from_core :
    ¬ ∃ x y z : Bool,
      (x, y) ∈ LGGR.cycleRelation .xy ∧
      (y, z) ∈ LGGR.cycleRelation .yz ∧
      (z, x) ∈ LGGR.cycleRelation .zx :=
  G.cycle_has_no_global_assignment.2.2

theorem no_boolean_3_cycle_from_core : ¬ ∃ x y z : Bool, x ≠ y ∧ y ≠ z ∧ z ≠ x :=
  G.cycle_has_no_global_assignment.2.2

theorem firstProjection_unequalPairs_from_core :
    LGGR.firstProjection LGGR.unequalPairs = Set.univ :=
  Set.eq_univ_of_forall fun b => G.cycle_has_no_global_assignment.1 b

theorem secondProjection_unequalPairs_from_core :
    LGGR.secondProjection LGGR.unequalPairs = Set.univ :=
  Set.eq_univ_of_forall fun b => G.cycle_has_no_global_assignment.2.1 b

theorem unequalPairs_nonempty_from_core : LGGR.unequalPairs.Nonempty :=
  let ⟨p, hp, _⟩ := G.cycle_has_no_global_assignment.1 false
  ⟨p, hp⟩

/-! ## The path countermodel without running intersection -/

def node : LGGR.PathNode → G.PathNode
  | .left => .left
  | .middle => .middle
  | .right => .right

def nodeInv : G.PathNode → LGGR.PathNode
  | .left => .left
  | .middle => .middle
  | .right => .right

theorem node_nodeInv (i : G.PathNode) : node (nodeInv i) = i := by cases i <;> rfl

theorem pathEdge_iff (i j : LGGR.PathNode) :
    LGGR.PathEdge i j ↔ G.PathEdge (node i) (node j) := by
  cases i <;> cases j <;> simp [LGGR.PathEdge, G.PathEdge, node]

theorem pathRelation_left :
    LGGR.pathRelation .left = {r | G.pathRelation .left r} := by
  ext r
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show r = fun _ => false from h]
    rfl
  · change r = fun _ => false
    funext x
    obtain rfl : x = ⟨(), trivial⟩ := Subtype.ext rfl
    exact h

theorem pathRelation_middle :
    LGGR.pathRelation .middle = {r | G.pathRelation .middle r} := by
  ext r
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  change r = fun x => False.elim x.2
  funext x
  exact False.elim x.2

theorem pathRelation_right :
    LGGR.pathRelation .right = {r | G.pathRelation .right r} := by
  ext r
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show r = fun _ => true from h]
    rfl
  · change r = fun _ => true
    funext x
    obtain rfl : x = ⟨(), trivial⟩ := Subtype.ext rfl
    exact h

theorem path_relation_nonempty_from_core (i : LGGR.PathNode) :
    (LGGR.pathRelation i).Nonempty := by
  cases i with
  | left => rw [pathRelation_left]; exact G.path_edge_nonempty_consistent_but_no_global.1 .left
  | middle =>
    rw [pathRelation_middle]; exact G.path_edge_nonempty_consistent_but_no_global.1 .middle
  | right => rw [pathRelation_right]; exact G.path_edge_nonempty_consistent_but_no_global.1 .right

theorem path_edge_projection_consistent_from_core {i j : LGGR.PathNode}
    (h : LGGR.PathEdge i j) :
    LGGR.SameProjection (LGGR.pathRelation i) (LGGR.pathRelation j) := by
  have core := G.path_edge_nonempty_consistent_but_no_global.2.1 (node i) (node j)
    ((pathEdge_iff i j).1 h)
  cases i <;> cases j <;>
    (try simp only [pathRelation_left, pathRelation_middle, pathRelation_right]) <;>
    exact (sameProjection_iff _ _).2 core

theorem path_has_no_global_solution_from_core : LGGR.PathAmbientSolutions = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun f hf => ?_
  refine G.path_edge_nonempty_consistent_but_no_global.2.2 ⟨f, fun i => ?_⟩
  cases i with
  | left =>
    have h : LGGR.pathLocal .left f ∈ LGGR.pathRelation .left := hf .left
    rw [pathRelation_left] at h
    exact h
  | middle => exact trivial
  | right =>
    have h : LGGR.pathLocal .right f ∈ LGGR.pathRelation .right := hf .right
    rw [pathRelation_right] at h
    exact h

theorem path_edge_nonempty_consistent_but_no_global_from_core :
    (∀ i, (LGGR.pathRelation i).Nonempty) ∧
    (∀ ⦃i j⦄, LGGR.PathEdge i j →
      LGGR.SameProjection (LGGR.pathRelation i) (LGGR.pathRelation j)) ∧
    LGGR.PathAmbientSolutions = ∅ :=
  ⟨path_relation_nonempty_from_core, fun _ _ h => path_edge_projection_consistent_from_core h,
    path_has_no_global_solution_from_core⟩

theorem path_running_intersection_fails_from_core :
    ¬ LGGR.RunningIntersection LGGR.PathEdge LGGR.pathScope := by
  intro hRI
  apply G.path_running_intersection_fails
  intro v i j hi hj
  have scope_iff : ∀ k : LGGR.PathNode, v ∈ LGGR.pathScope k ↔ G.pathScope (node k) v :=
    fun k => by cases k <;> exact Iff.rfl
  have mem : ∀ k : G.PathNode, G.pathScope k v → v ∈ LGGR.pathScope (nodeInv k) :=
    fun k hk => (scope_iff _).2 (by rw [node_nodeInv]; exact hk)
  have p := hRI v (nodeInv i) (nodeInv j) (mem i hi) (mem j hj)
  have q := reachable_map (F := G.OccurrenceEdge G.PathEdge G.pathScope v) node
    (fun a b h => ⟨(pathEdge_iff a b).1 h.1, (scope_iff a).1 h.2.1, (scope_iff b).1 h.2.2⟩) p
  rwa [node_nodeInv, node_nodeInv] at q

/-! ## The derived statements are the `LGGR` statements

Each `example` compiles only if the derived theorem and the `LGGR` theorem have the same type. -/

example : @agree_symm_from_core = @LGGR.agree_symm := rfl
example : @agree_of_disjoint_from_core = @LGGR.agree_of_disjoint := rfl
example : @agree_iff_overlap_eq_from_core = @LGGR.agree_iff_overlap_eq := rfl
example : @sameProjection_iff_matching_from_core = @LGGR.sameProjection_iff_matching := rfl
example : @sameProjection_symm_from_core = @LGGR.sameProjection_symm := rfl
example : @sameProjection_of_disjoint_from_core = @LGGR.sameProjection_of_disjoint := rfl
example : @restrict_glued_left_from_core = @LGGR.restrict_glued_left := rfl
example : @restrict_glued_right_from_core = @LGGR.restrict_glued_right := rfl
example : @extend_two_scope_root_from_core = @LGGR.extend_two_scope_root := rfl
example : @extend_two_scope_leaf_from_core = @LGGR.extend_two_scope_leaf := rfl
example : @two_scope_left_projection_from_core = @LGGR.two_scope_left_projection := rfl
example : @two_scope_right_projection_from_core = @LGGR.two_scope_right_projection := rfl
example : @two_scope_global_nonempty_iff_from_core = @LGGR.two_scope_global_nonempty_iff := rfl
example : @leaf_gluing_from_core = @LGGR.leaf_gluing := rfl
example : @agree_of_runningIntersection_from_core = @LGGR.agree_of_runningIntersection := rfl
example : @restrictions_agree_from_core = @LGGR.restrictions_agree := rfl
example : @restrict_glueRows_from_core = @LGGR.restrict_glueRows := rfl
example : @globalize_rows_from_core = @LGGR.globalize_rows := rfl
example : @globalize_rows_in_relations_from_core = @LGGR.globalize_rows_in_relations := rfl
example : @projection_sound_from_core = @LGGR.projection_sound := rfl
example : @projection_exact_iff_extendable_from_core = @LGGR.projection_exact_iff_extendable := rfl
example : @global_nonempty_iff_compatible_family_from_core = @LGGR.global_nonempty_iff_compatible_family := rfl
example : @firstSatisfying_complete_from_core = @LGGR.firstSatisfying_complete.{0} := rfl
example : @finiteLeafExtension_complete_from_core = @LGGR.finiteLeafExtension_complete := rfl
example : @cycle_has_no_global_assignment_from_core = @LGGR.cycle_has_no_global_assignment := rfl
example : @no_boolean_3_cycle_from_core = @LGGR.no_boolean_3_cycle := rfl
example : @firstProjection_unequalPairs_from_core = @LGGR.firstProjection_unequalPairs := rfl
example : @secondProjection_unequalPairs_from_core = @LGGR.secondProjection_unequalPairs := rfl
example : @unequalPairs_nonempty_from_core = @LGGR.unequalPairs_nonempty := rfl
example : @path_edge_nonempty_consistent_but_no_global_from_core = @LGGR.path_edge_nonempty_consistent_but_no_global := rfl
example : @path_running_intersection_fails_from_core = @LGGR.path_running_intersection_fails := rfl
example : @path_has_no_global_solution_from_core = @LGGR.path_has_no_global_solution := rfl
example : @path_edge_projection_consistent_from_core = @LGGR.path_edge_projection_consistent := rfl
example : @path_relation_nonempty_from_core = @LGGR.path_relation_nonempty := rfl

end CoreGlobalizationBridge

#print axioms CoreGlobalizationBridge.globalize_rows_from_core
#print axioms CoreGlobalizationBridge.projection_exact_iff_extendable_from_core
#print axioms CoreGlobalizationBridge.global_nonempty_iff_compatible_family_from_core
#print axioms CoreGlobalizationBridge.two_scope_global_nonempty_iff_from_core
#print axioms CoreGlobalizationBridge.leaf_gluing_from_core
#print axioms CoreGlobalizationBridge.finiteLeafExtension_complete_from_core
#print axioms CoreGlobalizationBridge.cycle_has_no_global_assignment_from_core
#print axioms CoreGlobalizationBridge.path_edge_nonempty_consistent_but_no_global_from_core
#print axioms CoreGlobalizationBridge.path_running_intersection_fails_from_core
