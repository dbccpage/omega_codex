namespace GluingCycleRepairNotes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Constructors denote directory names, Lean filename stems, or Rust filename
-- stems. srcInfo gives the full source suffix wherever a basename is not enough.
inductive Note where
  | archived_born_support | archived_ray_parity | bag_decomposed_probabilistic_repair
  | biased_cycle_feasibility | biased_cycle_parity_reduction | binary_cycle_feasibility
  | cap_bounded_elimination | cochain_exactness | cochain_rewiring
  | common_separator_probabilistic_repair | complete_cycle_repair
  | componentwise_probabilistic_repair | context_graph_boundary | cycle_contextual_fraction
  | delayed_cochain_defect | elimination_bags_probabilistic_repair | fill_free_elimination
  | finite_support_gluing | fractional_separator_packing | odd_cycle_repair
  | one_click_matching | pairwise_global_obstruction | probabilistic_gluing
  | probabilistic_running_intersection | rational_chsh_gluing | running_intersection_gluing
  | running_intersection_local_repair | two_context_probabilistic_repair
  deriving BEq

inductive LFile where
  | WeightedProfileDefect | OneClickGluing | BinaryCycleFeasibility
  | CochainExactness | RationalChshGluing | FiniteSupportGluing
  | CapBoundedElimination | ContextGraphBoundary | PairwiseGlobalObstruction
  deriving BEq

inductive SFile where
  | archived_born_support | one_click_gluing | forest_repair | biased_cycle
  | binary_cycle_feasibility | elimination | cochain_exactness | common_separator
  | componentwise | context_graph_boundary | finite_support_gluing | separator_packing
  | odd_cycle_repair | constraint_triangle | probabilistic_gluing | running_intersection
  | rational_chsh_gluing
  deriving BEq

inductive TFile where
  | archived_born_support | biased_cycle | binary_cycle_feasibility | cochain_exactness
  | constraint_triangle | context_graph_boundary | finite_support_gluing | odd_cycle_repair
  | one_click_gluing | probabilistic_gluing | rational_chsh_gluing
  deriving BEq

inductive Home where
  | der (id : Nat)
  | owe (id : Nat)
  deriving BEq

def home : LFile → Home
  | .FiniteSupportGluing        => .der 10593
  | .CapBoundedElimination      => .der 10587
  | .ContextGraphBoundary       => .der 10578
  | .PairwiseGlobalObstruction  => .der 10577
  | _                           => .owe 8032

def carried (l : LFile) : Bool :=
  match home l with
  | .der _ => true
  | .owe _ => false

def lkeys : List LFile :=
  [.WeightedProfileDefect, .OneClickGluing, .BinaryCycleFeasibility,
   .CochainExactness, .RationalChshGluing, .FiniteSupportGluing,
   .CapBoundedElimination, .ContextGraphBoundary, .PairwiseGlobalObstruction]

def skeys : List SFile :=
  [.archived_born_support, .one_click_gluing, .forest_repair, .biased_cycle,
   .binary_cycle_feasibility, .elimination, .cochain_exactness, .common_separator,
   .componentwise, .context_graph_boundary, .finite_support_gluing, .separator_packing,
   .odd_cycle_repair, .constraint_triangle, .probabilistic_gluing,
   .running_intersection, .rational_chsh_gluing]

def pg : String := "deficiency_lp/probabilistic_gluing/"

def srcInfo : SFile → String × TFile
  | .archived_born_support     => ("archived_born_support.rs", .archived_born_support)
  | .one_click_gluing          => ("one_click_gluing.rs", .one_click_gluing)
  | .forest_repair             => (pg ++ "forest_repair.rs", .probabilistic_gluing)
  | .biased_cycle              => (pg ++ "biased_cycle.rs", .biased_cycle)
  | .binary_cycle_feasibility  => ("binary_cycle_feasibility.rs", .binary_cycle_feasibility)
  | .elimination               => (pg ++ "elimination.rs", .probabilistic_gluing)
  | .cochain_exactness         => ("cochain_exactness.rs", .cochain_exactness)
  | .common_separator          => (pg ++ "common_separator.rs", .probabilistic_gluing)
  | .componentwise             => (pg ++ "componentwise.rs", .probabilistic_gluing)
  | .context_graph_boundary    => ("context_graph_boundary.rs", .context_graph_boundary)
  | .finite_support_gluing     => ("finite_support_gluing.rs", .finite_support_gluing)
  | .separator_packing         => (pg ++ "separator_packing.rs", .probabilistic_gluing)
  | .odd_cycle_repair          => ("odd_cycle_repair.rs", .odd_cycle_repair)
  | .constraint_triangle       => ("constraint_triangle.rs", .constraint_triangle)
  | .probabilistic_gluing      => ("deficiency_lp/probabilistic_gluing.rs", .probabilistic_gluing)
  | .running_intersection      => (pg ++ "running_intersection.rs", .probabilistic_gluing)
  | .rational_chsh_gluing      => ("rational_chsh_gluing.rs", .rational_chsh_gluing)

-- One entry per historical suite, not one entry per note citing the suite.
def history : List (TFile × Nat) :=
  [(.archived_born_support, 3), (.biased_cycle, 4), (.binary_cycle_feasibility, 8),
   (.cochain_exactness, 9), (.constraint_triangle, 2), (.context_graph_boundary, 5),
   (.finite_support_gluing, 9), (.odd_cycle_repair, 5), (.one_click_gluing, 7),
   (.probabilistic_gluing, 32), (.rational_chsh_gluing, 4)]

def tkeys : List TFile := history.map Prod.fst

structure Row where
  dir : Note
  lf : LFile
  sf : SFile

def rows : List Row :=
  [⟨.archived_born_support, .OneClickGluing, .archived_born_support⟩,
   ⟨.archived_ray_parity, .OneClickGluing, .one_click_gluing⟩,
   ⟨.bag_decomposed_probabilistic_repair, .WeightedProfileDefect, .forest_repair⟩,
   ⟨.biased_cycle_feasibility, .WeightedProfileDefect, .biased_cycle⟩,
   ⟨.biased_cycle_parity_reduction, .WeightedProfileDefect, .biased_cycle⟩,
   ⟨.binary_cycle_feasibility, .BinaryCycleFeasibility, .binary_cycle_feasibility⟩,
   ⟨.cap_bounded_elimination, .CapBoundedElimination, .elimination⟩,
   ⟨.cochain_exactness, .CochainExactness, .cochain_exactness⟩,
   ⟨.cochain_rewiring, .CochainExactness, .cochain_exactness⟩,
   ⟨.common_separator_probabilistic_repair, .WeightedProfileDefect, .common_separator⟩,
   ⟨.complete_cycle_repair, .BinaryCycleFeasibility, .binary_cycle_feasibility⟩,
   ⟨.componentwise_probabilistic_repair, .WeightedProfileDefect, .componentwise⟩,
   ⟨.context_graph_boundary, .ContextGraphBoundary, .context_graph_boundary⟩,
   ⟨.cycle_contextual_fraction, .BinaryCycleFeasibility, .binary_cycle_feasibility⟩,
   ⟨.delayed_cochain_defect, .CochainExactness, .cochain_exactness⟩,
   ⟨.elimination_bags_probabilistic_repair, .WeightedProfileDefect, .elimination⟩,
   ⟨.fill_free_elimination, .WeightedProfileDefect, .elimination⟩,
   ⟨.finite_support_gluing, .FiniteSupportGluing, .finite_support_gluing⟩,
   ⟨.fractional_separator_packing, .WeightedProfileDefect, .separator_packing⟩,
   ⟨.odd_cycle_repair, .RationalChshGluing, .odd_cycle_repair⟩,
   ⟨.one_click_matching, .OneClickGluing, .one_click_gluing⟩,
   ⟨.pairwise_global_obstruction, .PairwiseGlobalObstruction, .constraint_triangle⟩,
   ⟨.probabilistic_gluing, .WeightedProfileDefect, .probabilistic_gluing⟩,
   ⟨.probabilistic_running_intersection, .WeightedProfileDefect, .running_intersection⟩,
   ⟨.rational_chsh_gluing, .RationalChshGluing, .rational_chsh_gluing⟩,
   ⟨.running_intersection_gluing, .FiniteSupportGluing, .finite_support_gluing⟩,
   ⟨.running_intersection_local_repair, .WeightedProfileDefect, .forest_repair⟩,
   ⟨.two_context_probabilistic_repair, .WeightedProfileDefect, .running_intersection⟩]

def freq {α : Type} [BEq α] (xs : List α) (a : α) : Nat :=
  (xs.filter (fun x => x == a)).length

def hist {α : Type} [BEq α] (keys xs : List α) : List Nat :=
  keys.map (freq xs)

def refs : List LFile := rows.map Row.lf
def owedFiles : List LFile := lkeys.filter (fun l => home l == Home.owe 8032)

theorem note_partition :
    rows.length = 28 ∧ ∀ n : Note, freq (rows.map Row.dir) n = 1 := by
  refine ⟨rfl, ?_⟩
  intro n
  cases n <;> rfl

theorem keys_exactly_once :
    (∀ l : LFile, freq lkeys l = 1) ∧
    (∀ s : SFile, freq skeys s = 1) ∧
    (∀ t : TFile, freq tkeys t = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l; cases l <;> rfl
  · intro s; cases s <;> rfl
  · intro t; cases t <;> rfl

theorem lean_partition :
    lkeys.length = 9 ∧ hist lkeys refs = [12,3,3,3,2,2,1,1,1] :=
  ⟨rfl, rfl⟩

theorem ported_owed_partition :
    lkeys.filter carried =
      [.FiniteSupportGluing, .CapBoundedElimination, .ContextGraphBoundary,
       .PairwiseGlobalObstruction] ∧
    owedFiles = [.WeightedProfileDefect, .OneClickGluing, .BinaryCycleFeasibility,
                 .CochainExactness, .RationalChshGluing] ∧
    (refs.filter carried).length = 5 ∧
    (refs.filter (fun l => home l == Home.owe 8032)).length = 23 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rust_source_partition :
    skeys.length = 17 ∧
    hist skeys (rows.map Row.sf) = [1,2,2,2,3,3,3,1,1,1,2,1,1,1,1,2,1] :=
  ⟨rfl, rfl⟩

theorem rust_test_partition :
    tkeys.length = 11 ∧
    hist tkeys (rows.map (fun r => (srcInfo r.sf).2)) = [1,2,3,3,1,1,2,1,2,11,1] ∧
    (history.map Prod.snd).foldl Nat.add 0 = 88 :=
  ⟨rfl, rfl, rfl⟩

-- A frustrated triangle: the witnesses for different pairs need not coincide.
theorem triangle_pairs :
    (∃ a b c : Bool, a = b ∧ b = c) ∧
    (∃ a b c : Bool, a = b ∧ c ≠ a) ∧
    (∃ a b c : Bool, b = c ∧ c ≠ a) :=
  ⟨⟨false, false, false, rfl, rfl⟩,
   ⟨false, false, true, rfl, by decide⟩,
   ⟨false, true, true, rfl, by decide⟩⟩

theorem triangle_obstruction :
    ¬ (∃ a b c : Bool, a = b ∧ b = c ∧ c ≠ a) := by
  intro h
  obtain ⟨a, b, c, hab, hbc, hca⟩ := h
  exact hca (hab.trans hbc).symm

def flipSteps : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => Bool.not (flipSteps n b)

theorem even_flips (n : Nat) (b : Bool) : flipSteps (2*n) b = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2 * (n + 1) = (2*n + 1) + 1 := by omega
    rw [e]
    change Bool.not (Bool.not (flipSteps (2*n) b)) = b
    rw [ih] <;> cases b <;> rfl

theorem odd_cycle_no_return (n : Nat) (b : Bool) :
    flipSteps (2*n + 1) b ≠ b := by
  change Bool.not (flipSteps (2*n) b) ≠ b
  rw [even_flips n b]
  cases b <;> decide

-- A path is its starting vertex followed by its successive destinations.
def d {V : Type} (f : V → Int) (u v : V) : Int := f v - f u

def pathEnd {V : Type} : V → List V → V
  | a, [] => a
  | _, b :: bs => pathEnd b bs

def pathSum {V : Type} (f : V → Int) : V → List V → Int
  | _, [] => 0
  | a, b :: bs => d f a b + pathSum f b bs

theorem reverse_edge {V : Type} (f : V → Int) (u v : V) :
    d f v u = -(d f u v) := by
  unfold d
  omega

theorem path_telescopes {V : Type} (f : V → Int) (a : V) (bs : List V) :
    pathSum f a bs = f (pathEnd a bs) - f a := by
  induction bs generalizing a with
  | nil =>
    change 0 = f a - f a
    omega
  | cons b bs ih =>
    change (f b - f a) + pathSum f b bs = f (pathEnd b bs) - f a
    rw [ih b] <;> omega

theorem closed_cycle_sum {V : Type} (f : V → Int) (a : V) (bs : List V)
    (closed : pathEnd a bs = a) : pathSum f a bs = 0 := by
  rw [path_telescopes, closed] <;> omega

-- Values outside a bag's mask do not constrain the global section.
abbrev Word (K : Type) := K → Bool

def OnScope {K : Type} (mask g v : Word K) : Prop :=
  ∀ x, mask x = true → g x = v x

def splice {K : Type} (mask l r : Word K) : Word K :=
  fun x => if mask x = true then l x else r x

structure Bag (K : Type) where
  mask : Word K
  value : Word K

def Agree {K : Type} (b p : Bag K) : Prop :=
  ∀ x, b.mask x = true → p.mask x = true → b.value x = p.value x

def FitsAll {K : Type} (g : Word K) (bs : List (Bag K)) : Prop :=
  ∀ b ∈ bs, OnScope b.mask g b.value

def assemble {K : Type} : List (Bag K) → Word K
  | [] => fun _ => false
  | b :: bs => splice b.mask b.value (assemble bs)

-- The tail consists of older bags. A new root must be disjoint from them.
-- For a child, only its parent separator carries an agreement condition.
inductive Junction {K : Type} : List (Bag K) → Prop where
  | empty : Junction ([] : List (Bag K))
  | root {b : Bag K} {bs : List (Bag K)} (tail : Junction bs)
      (fresh : ∀ c ∈ bs, ∀ x, b.mask x = true → c.mask x = true → False) :
      Junction (b :: bs)
  | child {b p : Bag K} {bs : List (Bag K)} (tail : Junction bs) (parentIn : p ∈ bs)
      (running : ∀ c ∈ bs, ∀ x, b.mask x = true → c.mask x = true → p.mask x = true)
      (separator : Agree b p) : Junction (b :: bs)

theorem add_agreeing_bag {K : Type} {b : Bag K} {bs : List (Bag K)}
    (old : FitsAll (assemble bs) bs) (agree : ∀ c ∈ bs, Agree b c) :
    FitsAll (assemble (b :: bs)) (b :: bs) := by
  intro c hc x hx
  rcases List.mem_cons.mp hc with eq | hc
  · subst c
    simp [assemble, splice, hx]
  · cases hb : b.mask x with
    | false => simpa [assemble, splice, hb] using old c hc x hx
    | true  => simpa [assemble, splice, hb] using agree c hc x hb hx

theorem junction_sufficient {K : Type} {bs : List (Bag K)} (h : Junction bs) :
    FitsAll (assemble bs) bs := by
  induction h with
  | empty =>
    intro c hc
    cases hc
  | root tail fresh ih =>
    apply add_agreeing_bag ih
    intro c hc x hb hx
    exact False.elim (fresh c hc x hb hx)
  | child tail hp running sep ih =>
    apply add_agreeing_bag ih
    intro c hc x hb hx
    have hpX := running c hc x hb hx
    exact (sep x hb hpX).trans ((ih _ hp x hpX).symm.trans (ih c hc x hx))

def SupportedOn {K : Type} (m : Word K) (support : Word K → Prop) (g : Word K) : Prop :=
  ∃ v, support v ∧ OnScope m g v

-- Nonemptiness of the natural join is equivalent to intersecting separator
-- projections. The right-hand side asks for rows in the actual two supports.
theorem support_gluing_decomposition {K : Type} (m n : Word K)
    (L R : Word K → Prop) :
    (∃ g, SupportedOn m L g ∧ SupportedOn n R g) ↔
    (∃ l r, L l ∧ R r ∧ ∀ x, m x = true → n x = true → l x = r x) := by
  constructor
  · intro h
    obtain ⟨g, ⟨l, hl, gl⟩, ⟨r, hr, gr⟩⟩ := h
    exact ⟨l, r, hl, hr, fun x hx hy => (gl x hx).symm.trans (gr x hy)⟩
  · intro h
    obtain ⟨l, r, hl, hr, eq⟩ := h
    refine ⟨splice m l r, ⟨l, hl, ?_⟩, ⟨r, hr, ?_⟩⟩
    · intro x hx
      simp [splice, hx]
    · intro x hx
      cases hm : m x with
      | false => simp [splice, hm]
      | true  => simpa [splice, hm] using eq x hm hx

-- An evidence record is data. matchedReads denotes successful comparisons
-- with the pinned bytes and links; it is not populated by a citation.
structure Evidence where
  citations : List LFile
  suites : List (TFile × Nat)
  missingPorts : List LFile
  matchedReads : List Note

def ReferenceRecord (e : Evidence) : Prop :=
  e.citations = refs ∧ e.suites = history ∧ e.missingPorts = owedFiles

def NoteReadingCheck (e : Evidence) : Prop :=
  ∀ n : Note, n ∈ e.matchedReads

theorem note_reference_not_check :
    ¬ (∀ e : Evidence, ReferenceRecord e → NoteReadingCheck e) := by
  intro claim
  let e : Evidence := ⟨refs, history, owedFiles, []⟩
  have bad : Note.archived_born_support ∈ ([] : List Note) :=
    claim e ⟨rfl, rfl, rfl⟩ .archived_born_support
  cases bad

#print axioms note_partition
#print axioms keys_exactly_once
#print axioms lean_partition
#print axioms ported_owed_partition
#print axioms rust_source_partition
#print axioms rust_test_partition
#print axioms triangle_pairs
#print axioms triangle_obstruction
#print axioms even_flips
#print axioms odd_cycle_no_return
#print axioms reverse_edge
#print axioms path_telescopes
#print axioms closed_cycle_sum
#print axioms add_agreeing_bag
#print axioms junction_sufficient
#print axioms support_gluing_decomposition
#print axioms note_reference_not_check

end GluingCycleRepairNotes
