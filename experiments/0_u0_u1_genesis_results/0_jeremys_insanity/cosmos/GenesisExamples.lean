/-
Provenance: experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/genesis_math/GenesisExamples.lean
Statements unchanged. Init only. AuthorityEffect: None.
-/
/-!
# Condensed Genesis examples
Fresh finite and conditional models from the supplied discussions.
Lean 4.33.0; implicit Init only. Historical project proofs are not imported.
See GENESIS_MATH.md for equations, scope, and source-reported open claims.
-/

namespace GenesisExamples.Progress

def Collapsed {X Test : Type} (read : X → Test → Bool) (x y : X) : Prop :=
  ∀ test, read x test = read y test

theorem collapsed_of_no_tests {X Test : Type} (read : X → Test → Bool)
    (noTests : ∀ _test : Test, False) (x y : X) : Collapsed read x y := by
  intro test
  exact (noTests test).elim

def emptyRead (_x : Bool) : Empty → Bool := Empty.elim

theorem distinct_and_collapsed : false ≠ true ∧ Collapsed emptyRead false true :=
  ⟨by decide, collapsed_of_no_tests emptyRead (fun test => nomatch test) false true⟩

def markedRead (x : Bool) (_test : Unit) : Bool := x

theorem unary_mark_separates : ¬ Collapsed markedRead false true := by
  intro h
  have collapsedEq : false = true := h ()
  cases collapsedEq

def Obstruction {X Test : Type} (read : X → Test → Bool)
    (demand : X → X → Prop) (x y : X) : Prop :=
  demand x y ∧ Collapsed read x y

theorem obstruction_iff_demand {X Test : Type} (read : X → Test → Bool)
    (demand : X → X → Prop) (x y : X) (h : Collapsed read x y) :
    Obstruction read demand x y ↔ demand x y :=
  ⟨And.left, fun required => ⟨required, h⟩⟩

theorem demanded_pair_obstructed :
    Obstruction emptyRead (fun x y => x ≠ y) false true :=
  distinct_and_collapsed

def Quiescent {X Test : Type} (read : X → Test → Bool)
    (demand : X → X → Prop) : Prop :=
  ∀ x y, ¬ Obstruction read demand x y

theorem no_demand_quiescent {X Test : Type} (read : X → Test → Bool) :
    Quiescent read (fun _ _ => False) := by
  intro x y h
  exact h.1

theorem quiescent_with_distinct_collapsed_pair :
    Quiescent emptyRead (fun _ _ => False) ∧
      false ≠ true ∧ Collapsed emptyRead false true :=
  ⟨no_demand_quiescent emptyRead, distinct_and_collapsed⟩

-- Each counted round must strictly decrease the supplied natural-number budget.
theorem strict_decrease_budget (remaining : Nat → Nat) :
    ∀ k, (∀ t, t < k → remaining (t + 1) < remaining t) →
      k + remaining k ≤ remaining 0 := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa only [Nat.zero_add] using (Nat.le_refl (remaining 0))
  | succ k ih =>
      intro decreases
      have previous : k + remaining k ≤ remaining 0 :=
        ih (fun t ht => decreases t (Nat.lt_trans ht (Nat.lt_succ_self k)))
      have last : remaining (k + 1) + 1 ≤ remaining k :=
        Nat.succ_le_of_lt (decreases k (Nat.lt_succ_self k))
      calc
        (k + 1) + remaining (k + 1) = k + (remaining (k + 1) + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1]
        _ ≤ k + remaining k := Nat.add_le_add_left last k
        _ ≤ remaining 0 := previous

theorem rounds_le_initial_budget (remaining : Nat → Nat) (k : Nat)
    (decreases : ∀ t, t < k → remaining (t + 1) < remaining t) :
    k ≤ remaining 0 :=
  Nat.le_trans (Nat.le_add_right k (remaining k))
    (strict_decrease_budget remaining k decreases)

-- The pair budget is an assumption here; this does not enumerate pairs or model a driver.
theorem rounds_le_supplied_pair_budget (remaining : Nat → Nat) (k N : Nat)
    (decreases : ∀ t, t < k → remaining (t + 1) < remaining t)
    (initialBound : remaining 0 ≤ N * (N - 1) / 2) :
    k ≤ N * (N - 1) / 2 :=
  Nat.le_trans (rounds_le_initial_budget remaining k decreases) initialBound

end GenesisExamples.Progress

namespace GenesisExamples.Difference

-- A supplied relation witness is not host inequality without a refusal law.
theorem ne_of_local_refusal {X : Type} {r : X → X → Prop} {a b : X}
    (hab : r a b) (haa : ¬ r a a) : a ≠ b := by
  intro h; subst b; exact haa hab

theorem singleton_assertion : ∃ r : Unit → Unit → Prop, r () () :=
  ⟨fun _ _ => True, trivial⟩

theorem host_ne_without_relation :
    ∃ r : Bool → Bool → Prop, false ≠ true ∧ ¬ r false true :=
  ⟨fun _ _ => False, Bool.noConfusion, id⟩

theorem preserved_edge_ne {X Y : Type} {r : X → X → Prop}
    (f : X → Y) (s : Y → Y → Prop) (hirr : ∀ y, ¬ s y y)
    (hpres : ∀ x x', r x x' → s (f x) (f x')) {a b : X} (hab : r a b) :
    f a ≠ f b := ne_of_local_refusal (hpres a b hab) (hirr (f a))

theorem no_decoder {X P Y : Type} (rep : X → P) (need : X → Y) (a b : X)
    (hs : rep a = rep b) (hn : need a ≠ need b) :
    ¬ ∃ g : P → Y, ∀ x, g (rep x) = need x := by
  rintro ⟨g, hg⟩; apply hn; rw [← hg a, ← hg b, hs]

-- The operational conclusion requires the displayed factorization.
theorem changed_result_requires_changed_support {X S Y : Type}
    (support : X → S) (run : X → Y) (g : S → Y)
    (hfactor : ∀ x, run x = g (support x)) {a b : X} (h : run a ≠ run b) :
    support a ≠ support b := by
  intro hs; apply h; rw [hfactor a, hfactor b, hs]

theorem output_can_escape_support :
    ∃ (support : Bool → Unit) (run : Bool → Bool),
      support false = support true ∧ run false ≠ run true :=
  ⟨fun _ => (), id, rfl, Bool.noConfusion⟩

def D2 (x y : Bool) : Prop := x = false ∧ y = true
def S2 (x y : Bool) : Prop := x ≠ y
def Collapses {Y : Type} (r : Bool → Bool → Prop) (q : Bool → Y) : Prop :=
  ∃ x y, r x y ∧ q x = q y

theorem D2_collapses_iff {Y : Type} (q : Bool → Y) :
    Collapses D2 q ↔ q false = q true := by
  constructor
  · rintro ⟨x, y, ⟨rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨false, true, ⟨rfl, rfl⟩, h⟩

theorem S2_collapses_iff {Y : Type} (q : Bool → Y) :
    Collapses S2 q ↔ q false = q true := by
  constructor
  · rintro ⟨x, y, hxy, hq⟩
    cases x <;> cases y
    · exact False.elim (hxy rfl)
    · exact hq
    · exact hq.symm
    · exact False.elim (hxy rfl)
  · intro h; exact ⟨false, true, Bool.noConfusion, h⟩

theorem same_collapse_test {Y : Type} (q : Bool → Y) :
    Collapses D2 q ↔ Collapses S2 q :=
  (D2_collapses_iff q).trans (S2_collapses_iff q).symm

theorem D2_preserving_rigid (f : Bool → Bool)
    (hpres : ∀ x y, D2 x y → D2 (f x) (f y)) : ∀ x, f x = x := by
  have h := hpres false true ⟨rfl, rfl⟩
  intro x; cases x
  · exact h.1
  · exact h.2

theorem S2_swap : ∀ x y : Bool, S2 x y ↔ S2 (!x) (!y) := by
  intro x y; cases x <;> cases y <;> unfold S2 <;> decide

theorem D2_not_swap : ¬ (∀ x y : Bool, D2 x y ↔ D2 (!x) (!y)) := by
  unfold D2; decide

theorem swap_invariant_cannot_separate {Y : Type} (f : Bool → Y)
    (hinv : ∀ x, f (!x) = f x) : f false = f true := (hinv false).symm

theorem swap_has_no_fixed_point : ¬ ∃ x : Bool, !x = x := by decide

-- Deterministic maps can be equivariant when the target also swaps.
theorem deterministic_id_equivariant :
    (∀ x : Bool, (id (!x) : Bool) = !(id x)) ∧ id false ≠ id true :=
  ⟨fun _ => rfl, Bool.noConfusion⟩

end GenesisExamples.Difference

namespace GenesisExamples.Boundary

structure Triangle where
  e01 : Bool
  e02 : Bool
  e12 : Bool
  face : Bool

def complete (t : Triangle) : Prop :=
  t.e01 = true ∧ t.e02 = true ∧ t.e12 = true

def hollow : Triangle := ⟨true, true, true, false⟩
def filled : Triangle := ⟨true, true, true, true⟩

theorem same_boundary_different_filling :
    (hollow.e01, hollow.e02, hollow.e12) =
      (filled.e01, filled.e02, filled.e12) ∧ hollow.face ≠ filled.face := by
  decide

theorem complete_boundary_does_not_force_face :
    ¬ ∀ t : Triangle, complete t → t.face = true := by
  intro h
  have bad : false = true := h hollow ⟨rfl, rfl, rfl⟩
  exact Bool.noConfusion bad

-- Supplied integer chains and orientation; not generated from a bare graph.
abbrev Chain := Int × Int × Int

def d1 (e : Chain) : Chain :=
  (-(e.1 + e.2.1), e.1 - e.2.2, e.2.1 + e.2.2)

def d2 (t : Int) : Chain := (t, -t, t)

theorem boundary_squared_zero (t : Int) : d1 (d2 t) = (0, 0, 0) := by
  simp [d1, d2]
  constructor <;> omega

theorem opposite_orientation_squared_zero (t : Int) :
    d1 (d2 (-t)) = (0, 0, 0) := boundary_squared_zero (-t)

theorem tetrahedron_euler_counts :
    (4 - 6 : Int) = -2 ∧
    (4 - 6 + 4 : Int) = 2 ∧
    (4 - 6 + 4 - 1 : Int) = 1 := by decide

-- Outer-first addresses; parent is a partial operation in this supplied syntax.
abbrev Address := List Bool

def down (a : Address) (side : Bool) : Address := a ++ [side]

def parent : Address → Option Address
  | [] => none
  | a@(_ :: _) => some a.dropLast

theorem nested_address_example :
    down [false] true = [false, true] ∧
    parent [false, true] = some [false] ∧ parent [] = none := by
  decide

end GenesisExamples.Boundary

namespace GenesisExamples.EdgeReplay

abbrev Edge := Bool × Bool
def rename (a : Edge) : Edge := (!a.1, !a.2)
def e : Edge := (false, true)
def reverse : Edge := (true, false)

def appendEdge (edges : List Edge) (a : Edge) : List Edge :=
  edges ++ [a]

-- Declared cost: two fixed labels plus the number of edge occurrences.
def cost (edges : List Edge) : Nat := 2 + edges.length

theorem one_swap_changes : rename e ≠ e := by decide
theorem two_swaps_return : rename (rename e) = e := rfl
theorem swap_is_reverse : rename e = reverse := rfl
theorem reverse_is_fresh : reverse ∉ [e] := by decide

theorem append_reverse_commutes_with_swap :
    (appendEdge [e] reverse).map rename =
      appendEdge ([e].map rename) (rename reverse) := rfl

theorem concrete_sizes :
    cost [e] = 3 ∧ cost (appendEdge [e] reverse) = 4 := by decide

theorem concrete_gap :
    cost (appendEdge [e] reverse) - cost [e] = 1 := rfl

theorem swapped_gap :
    cost ((appendEdge [e] reverse).map rename) -
      cost ([e].map rename) = 1 := rfl

theorem same_cost_different_edge :
    cost [e] = cost [rename e] ∧ e ≠ rename e := by decide

end GenesisExamples.EdgeReplay

-- Complete audit of the 41 named theorems above.
#print axioms GenesisExamples.Progress.collapsed_of_no_tests
#print axioms GenesisExamples.Progress.distinct_and_collapsed
#print axioms GenesisExamples.Progress.unary_mark_separates
#print axioms GenesisExamples.Progress.obstruction_iff_demand
#print axioms GenesisExamples.Progress.demanded_pair_obstructed
#print axioms GenesisExamples.Progress.no_demand_quiescent
#print axioms GenesisExamples.Progress.quiescent_with_distinct_collapsed_pair
#print axioms GenesisExamples.Progress.strict_decrease_budget
#print axioms GenesisExamples.Progress.rounds_le_initial_budget
#print axioms GenesisExamples.Progress.rounds_le_supplied_pair_budget
#print axioms GenesisExamples.Difference.ne_of_local_refusal
#print axioms GenesisExamples.Difference.singleton_assertion
#print axioms GenesisExamples.Difference.host_ne_without_relation
#print axioms GenesisExamples.Difference.preserved_edge_ne
#print axioms GenesisExamples.Difference.no_decoder
#print axioms GenesisExamples.Difference.changed_result_requires_changed_support
#print axioms GenesisExamples.Difference.output_can_escape_support
#print axioms GenesisExamples.Difference.D2_collapses_iff
#print axioms GenesisExamples.Difference.S2_collapses_iff
#print axioms GenesisExamples.Difference.same_collapse_test
#print axioms GenesisExamples.Difference.D2_preserving_rigid
#print axioms GenesisExamples.Difference.S2_swap
#print axioms GenesisExamples.Difference.D2_not_swap
#print axioms GenesisExamples.Difference.swap_invariant_cannot_separate
#print axioms GenesisExamples.Difference.swap_has_no_fixed_point
#print axioms GenesisExamples.Difference.deterministic_id_equivariant
#print axioms GenesisExamples.Boundary.same_boundary_different_filling
#print axioms GenesisExamples.Boundary.complete_boundary_does_not_force_face
#print axioms GenesisExamples.Boundary.boundary_squared_zero
#print axioms GenesisExamples.Boundary.opposite_orientation_squared_zero
#print axioms GenesisExamples.Boundary.tetrahedron_euler_counts
#print axioms GenesisExamples.Boundary.nested_address_example
#print axioms GenesisExamples.EdgeReplay.one_swap_changes
#print axioms GenesisExamples.EdgeReplay.two_swaps_return
#print axioms GenesisExamples.EdgeReplay.swap_is_reverse
#print axioms GenesisExamples.EdgeReplay.reverse_is_fresh
#print axioms GenesisExamples.EdgeReplay.append_reverse_commutes_with_swap
#print axioms GenesisExamples.EdgeReplay.concrete_sizes
#print axioms GenesisExamples.EdgeReplay.concrete_gap
#print axioms GenesisExamples.EdgeReplay.swapped_gap
#print axioms GenesisExamples.EdgeReplay.same_cost_different_edge
