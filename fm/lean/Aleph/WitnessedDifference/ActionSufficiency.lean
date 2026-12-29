import Aleph.«1.1.0.0.141.ProposalAdmissionBridge»

/-!
# Action sufficiency on listed carriers, Helly-2 failure, acting costs 1 while identifying costs 11

Source: Cognitive Warfare repository (CW) at revision
15df75f8c153e30a7f5902447fef7e310ed10b2d: `lean4/Finite.lean` (`policy_iff_fibers`, which
uses a choice principle and a chosen witness), `documentation/programme/research_core.md`
sections 3 to 5, `documentation/programme/claims.md` (ACT-04, ACT-05, ACT-06),
`fixtures/institution.json` (fixture `three-way-v1`), `witnessed_decisions/demo.py`. This
module is a Lean 4.33 core-only reconstruction, not a copy: carriers are lists and the
policy is built by `List.find?`, so no choice principle is used.

Layer: formal distinction (a policy on the report exists iff every occupied report class has
a common permitted action), with the two fixtures decided as a structural obstruction
(Helly-2 failure) and an exact finite comparison. It is not an operational specification, not
a performed witnessing, not a statement about institutions or mandates, and not a general
optimisation theorem.

Content. `policy_iff_fibers` states: over any listed carriers (any `P`, `D`, `Act`), a
listed policy `pi : D -> Act` with `allowed p (pi (Q p)) = true` for every listed `p` exists
iff for every listed `p0` some action of `dflt :: acts` is permitted for every listed `p`
with `Q p = Q p0`. The policy is `policy`, a `List.find?` over `acts` on the test
`fiberOK`, falling back to `dflt`. `policy_iff_fibers_complete` removes the restriction to
listed actions when `acts` lists every action. `empty_action_no_policy` and
`empty_fiber_condition_vacuous` state the countermodel for the default. The query
corollary `query_policy_iff_fiberConstant` states, with `allowed p y := (y = q p)` over
a full listing of the carrier, that deciding `q` from `Q` is exactly the bridge's
`FiberConstant Q q`. Fixtures: `helly_pairwise_share` and `helly_no_common_action` state
that three models with permitted actions {a,b}, {b,c}, {a,c} pairwise share an action and
have none in common; `helly_no_constant_policy` carries that failure through the iff.
`full_signature_policy` states that reporting both test outcomes gives an acting policy on
the fixture. The tree class `Tree` (stop, or run a test and branch on its Boolean outcome),
its non-repeating filter `nr`, the nine-element list `allTrees` and `allTrees_complete`
(every non-repeating tree is listed) define the comparison class. `act_min_cost` states the
least worst-case cost of an acting tree is 1; `identify_min_cost` states the least
worst-case cost of an identifying tree is 11.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `DecidableEq` on the report type `D` (needed for the fiber test) and on fixture types.
* Listed carriers: models and actions are given as lists; nothing is said about models or
  actions outside the lists.
* Permissions are `Bool`-valued (`allowed : P -> Act -> Bool`), a stipulated table.
* The declared default action `dflt : Act` is an admission: it is what makes the policy total
  on unoccupied reports (see `empty_action_no_policy`).
* Fixture: deterministic truthful test table, the true model is among the three, tests
  have Boolean outcomes, prices are `Nat` (1 and 10).
* The comparison class is non-repeating adaptive trees over exactly `t1`, `t2`; cost is
  worst case over the three models of the total price of the tests on that model's path.

Restated. The legacy `policy_iff_fibers` relies on a choice principle (and chosen
witnesses); here the right side is stated over `dflt :: acts` and the left side
requires `pi d` to be a listed action, because with an unrestricted `pi : D -> Act` the
forward direction would give an action not in `acts`. The unrestricted version is
`policy_iff_fibers_complete` under the extra assumption that `acts` lists every action.
The source's "full signature" passage (research_core.md, section 5: if every
full-signature class has a common action, acquiring all tests yields a policy) is carried
only as the instance of the iff for the signature report on the fixture
(`full_signature_policy`) plus the query special case; the source's no-solution
certificate for an indistinguishable conflicting subset (ACT-06) is not stated as a
general theorem. ACT-04 (pairwise overlap misses the three-way conflict) is carried by
the three Helly theorems on the fixture, not on arbitrary families. The ratio 11 to 1 is
specific to this fixture and these prices.

Left out: the general no-solution certificate (ACT-06); other fixtures and the
demo's receipts; budgets; any mandate or institutional reading; repeated or randomized
tests; unreliable tests.

Negative fixtures. `empty_action_no_policy` (no default, no policy);
`helly_no_common_action` and `helly_no_constant_policy` (Helly-2 failure);
`stop_not_acting` (the zero-test tree does not solve acting, the cost-fixture view of the
Helly-2 failure); `t2_alone_acting` (t2 alone solves acting at cost 10, so the minimum
compares trees); `t1_alone_not_identifying` and `t2_alone_not_identifying` (neither test
alone identifies).

Minima. Acting: task = every leaf's models share a permitted action; comparison class = the
non-repeating adaptive trees over {t1, t2} (`nr [] t`, listed by `allTrees`); cost
measure = worst case over m1, m2, m3 of the total price of tests on the model's path;
minimum 1 (`act_min_cost`). Identifying: task = every leaf is reached by at most one model;
same class and measure; minimum 11 (`identify_min_cost`). Both are values on this fixture,
not general bounds.
-/

namespace WitnessedDifference.ActionSufficiency

universe u v w

/-! ## The iff on listed carriers -/

def fiberOK {P : Type u} {D : Type v} {Act : Type w} [DecidableEq D]
    (ps : List P) (Q : P → D) (allowed : P → Act → Bool) (d : D) (a : Act) : Bool :=
  ps.all (fun p => !(decide (Q p = d)) || allowed p a)

def policy {P : Type u} {D : Type v} {Act : Type w} [DecidableEq D]
    (ps : List P) (Q : P → D) (allowed : P → Act → Bool)
    (acts : List Act) (dflt : Act) (d : D) : Act :=
  (acts.find? (fiberOK ps Q allowed d)).getD dflt

theorem fiberOK_iff {P : Type u} {D : Type v} {Act : Type w} [DecidableEq D]
    (ps : List P) (Q : P → D) (allowed : P → Act → Bool) (d : D) (a : Act) :
    fiberOK ps Q allowed d a = true ↔ ∀ p, p ∈ ps → Q p = d → allowed p a = true := by
  unfold fiberOK
  rw [List.all_eq_true]
  constructor
  · intro h p hp hq
    have := h p hp
    simp [hq] at this
    exact this
  · intro h p hp
    by_cases hq : Q p = d
    · simp [hq, h p hp hq]
    · simp [hq]

theorem policy_listed {P : Type u} {D : Type v} {Act : Type w} [DecidableEq D]
    (ps : List P) (Q : P → D) (allowed : P → Act → Bool)
    (acts : List Act) (dflt : Act) (d : D) : policy ps Q allowed acts dflt d ∈ dflt :: acts := by
  unfold policy
  cases h : acts.find? (fiberOK ps Q allowed d) with
  | none => simp
  | some a => exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some h)

theorem policy_fiber_ok {P : Type u} {D : Type v} {Act : Type w} [DecidableEq D]
    (ps : List P) (Q : P → D) (allowed : P → Act → Bool)
    (acts : List Act) (dflt : Act) (d : D) (a : Act) (ha : a ∈ dflt :: acts)
    (hgood : fiberOK ps Q allowed d a = true) :
    fiberOK ps Q allowed d (policy ps Q allowed acts dflt d) = true := by
  unfold policy
  cases h : acts.find? (fiberOK ps Q allowed d) with
  | none =>
    have hn := List.find?_eq_none.mp h
    cases List.mem_cons.mp ha with
    | inl e => rw [← e]; exact hgood
    | inr hm => exact absurd hgood (by simpa using hn a hm)
  | some a' => exact List.find?_some h

theorem policy_iff_fibers {P : Type u} {D : Type v} {Act : Type w} [DecidableEq D]
    (ps : List P) (Q : P → D) (allowed : P → Act → Bool)
    (acts : List Act) (dflt : Act) :
    (∃ pi : D → Act, (∀ d, pi d ∈ dflt :: acts) ∧
        ∀ p, p ∈ ps → allowed p (pi (Q p)) = true) ↔
    (∀ p0, p0 ∈ ps → ∃ a, a ∈ dflt :: acts ∧
        ∀ p, p ∈ ps → Q p = Q p0 → allowed p a = true) := by
  constructor
  · rintro ⟨pi, hmem, hpi⟩ p0 hp0
    refine ⟨pi (Q p0), hmem _, ?_⟩
    intro p hp hq
    rw [← hq]
    exact hpi p hp
  · intro h
    refine ⟨policy ps Q allowed acts dflt, policy_listed ps Q allowed acts dflt, ?_⟩
    intro p hp
    obtain ⟨a, ha, hgood⟩ := h p hp
    have h1 := policy_fiber_ok ps Q allowed acts dflt (Q p) a ha
      ((fiberOK_iff ps Q allowed (Q p) a).mpr (fun p' hp' hq => hgood p' hp' hq))
    exact (fiberOK_iff ps Q allowed (Q p) _).mp h1 p hp rfl

theorem policy_iff_fibers_complete {P : Type u} {D : Type v} {Act : Type w} [DecidableEq D]
    (ps : List P) (Q : P → D) (allowed : P → Act → Bool)
    (acts : List Act) (dflt : Act) (hcomplete : ∀ a, a ∈ acts) :
    (∃ pi : D → Act, ∀ p, p ∈ ps → allowed p (pi (Q p)) = true) ↔
    (∀ p0, p0 ∈ ps → ∃ a : Act, ∀ p, p ∈ ps → Q p = Q p0 → allowed p a = true) := by
  constructor
  · rintro ⟨pi, hpi⟩ p0 hp0
    refine ⟨pi (Q p0), ?_⟩
    intro p hp hq
    rw [← hq]
    exact hpi p hp
  · intro h
    have h' := (policy_iff_fibers ps Q allowed acts dflt).mpr
      (fun p0 hp0 => by
        obtain ⟨a, ha⟩ := h p0 hp0
        exact ⟨a, List.mem_cons_of_mem _ (hcomplete a), ha⟩)
    obtain ⟨pi, _, hpi⟩ := h'
    exact ⟨pi, hpi⟩

/-! ## The default is an admission -/

theorem empty_fiber_condition_vacuous :
    ∀ p0, p0 ∈ ([] : List Unit) →
      ∃ a, a ∈ ([] : List Empty) ∧
        ∀ p, p ∈ ([] : List Unit) → (fun _ : Unit => ()) p = (fun _ : Unit => ()) p0 →
          (fun (_ : Unit) (_ : Empty) => true) p a = true := by
  intro p0 hp0
  cases hp0

theorem empty_action_no_policy : ¬ Nonempty (Unit → Empty) := by
  rintro ⟨pi⟩
  exact (pi ()).elim

/-! ## Query corollary, with the bridge's fiber constancy -/

theorem query_policy_iff_fiberConstant {P : Type u} {D : Type v} {Y : Type w}
    [DecidableEq D] [DecidableEq Y]
    (ps : List P) (hall : ∀ p, p ∈ ps) (Q : P → D) (q : P → Y) (dflt : Y) :
    (∃ pi : D → Y, (∀ d, pi d ∈ dflt :: ps.map q) ∧ ∀ p, p ∈ ps → pi (Q p) = q p) ↔
    WitnessedDifference.ProposalAdmissionBridge.FiberConstant Q q := by
  have key := policy_iff_fibers ps Q (fun p y => decide (y = q p)) (ps.map q) dflt
  constructor
  · rintro ⟨pi, hmem, hpi⟩ x y hxy
    have hx := hpi x (hall x)
    have hy := hpi y (hall y)
    rw [hxy] at hx
    exact hx.symm.trans hy
  · intro hfc
    have hr := key.mpr (by
      intro p0 _
      refine ⟨q p0, List.mem_cons_of_mem _ (List.mem_map_of_mem (hall p0)), ?_⟩
      intro p _ hq
      simp [hfc p p0 hq])
    obtain ⟨pi, hmem, hpi⟩ := hr
    exact ⟨pi, hmem, fun p hp => by simpa using hpi p hp⟩

/-! ## Helly-2 fixture -/

inductive Mod | m1 | m2 | m3
  deriving DecidableEq

inductive Act3 | a | b | c
  deriving DecidableEq

def models : List Mod := [.m1, .m2, .m3]
def actions : List Act3 := [.a, .b, .c]

def perm : Mod → Act3 → Bool
  | .m1, .a => true
  | .m1, .b => true
  | .m2, .b => true
  | .m2, .c => true
  | .m3, .a => true
  | .m3, .c => true
  | _, _ => false

theorem helly_pairwise_share :
    ∀ p, p ∈ models → ∀ q, q ∈ models → ∃ x, x ∈ actions ∧ perm p x = true ∧ perm q x = true := by
  decide

theorem helly_no_common_action :
    ¬ ∃ x, x ∈ actions ∧ ∀ p, p ∈ models → perm p x = true := by
  decide

theorem helly_no_constant_policy :
    ¬ ∃ pi : Unit → Act3, (∀ d, pi d ∈ Act3.a :: actions) ∧
        ∀ p, p ∈ models → perm p (pi ((fun _ : Mod => ()) p)) = true := by
  intro h
  have h2 := (policy_iff_fibers models (fun _ : Mod => ()) perm actions Act3.a).mp h
    Mod.m1 (by decide)
  have : ∃ x, x ∈ Act3.a :: actions ∧ ∀ p, p ∈ models → perm p x = true := by
    obtain ⟨x, hx, hg⟩ := h2
    exact ⟨x, hx, fun p hp => hg p hp rfl⟩
  revert this
  decide

/-! ## Tests, trees, costs -/

inductive Tst | t1 | t2
  deriving DecidableEq

def outcome : Tst → Mod → Bool
  | .t1, .m1 => false
  | .t1, _ => true
  | .t2, .m3 => true
  | .t2, _ => false

def price : Tst → Nat
  | .t1 => 1
  | .t2 => 10

inductive Tree
  | stop : Tree
  | run : Tst → Tree → Tree → Tree
  deriving DecidableEq

/-- Non-repeating along every path: `used` is the list of tests already run. -/
def nr (used : List Tst) : Tree → Bool
  | .stop => true
  | .run t z o => !(used.contains t) && nr (t :: used) z && nr (t :: used) o

def pathOf (m : Mod) : Tree → List (Tst × Bool)
  | .stop => []
  | .run t z o =>
    (t, outcome t m) :: (match outcome t m with
      | true => pathOf m o
      | false => pathOf m z)

def costOf (m : Mod) : Tree → Nat
  | .stop => 0
  | .run t z o =>
    price t + (match outcome t m with
      | true => costOf m o
      | false => costOf m z)

def worst (t : Tree) : Nat := models.foldr (fun m acc => max (costOf m t) acc) 0

/-- Acting task: models reaching the same leaf share a permitted action. -/
def solvesAct (t : Tree) : Prop :=
  ∀ p0, p0 ∈ models → ∃ x, x ∈ actions ∧
    ∀ p, p ∈ models → pathOf p t = pathOf p0 t → perm p x = true

/-- Identification task: each leaf is reached by at most one model. -/
def solvesId (t : Tree) : Prop :=
  ∀ p, p ∈ models → ∀ q, q ∈ models → pathOf p t = pathOf q t → p = q

instance (t : Tree) : Decidable (solvesAct t) := by unfold solvesAct; infer_instance
instance (t : Tree) : Decidable (solvesId t) := by unfold solvesId; infer_instance

def sub2 (x : Tst) : List Tree := [.stop, .run x .stop .stop]

def allTrees : List Tree :=
  [.stop] ++
  (sub2 .t2).flatMap (fun z => (sub2 .t2).map (fun o => Tree.run .t1 z o)) ++
  (sub2 .t1).flatMap (fun z => (sub2 .t1).map (fun o => Tree.run .t2 z o))

theorem allTrees_length : allTrees.length = 9 := by decide

theorem nr_nil_tree_stop (x y : Tst) (hxy : x ≠ y) (z : Tree)
    (h : nr [x, y] z = true) : z = .stop := by
  cases z with
  | stop => rfl
  | run c z' o' =>
    exfalso
    cases x <;> cases y <;> cases c <;> simp [nr] at h hxy

theorem nr_one_tree (x y : Tst) (hxy : x ≠ y) (z : Tree)
    (h : nr [x] z = true) : z = .stop ∨ z = .run y .stop .stop := by
  cases z with
  | stop => exact Or.inl rfl
  | run c z' o' =>
    right
    cases x <;> cases y <;> cases c <;> simp [nr] at h hxy ⊢
    all_goals first
      | (rw [nr_nil_tree_stop _ _ (by decide) z' h.1, nr_nil_tree_stop _ _ (by decide) o' h.2]; simp)

theorem allTrees_complete (t : Tree) (h : nr [] t = true) : t ∈ allTrees := by
  cases t with
  | stop => decide
  | run a z o =>
    cases a <;> simp [nr] at h
    · rcases nr_one_tree .t1 .t2 (by decide) z h.1 with hz | hz <;>
      rcases nr_one_tree .t1 .t2 (by decide) o h.2 with ho | ho <;>
      (subst hz; subst ho; decide)
    · rcases nr_one_tree .t2 .t1 (by decide) z h.1 with hz | hz <;>
      rcases nr_one_tree .t2 .t1 (by decide) o h.2 with ho | ho <;>
      (subst hz; subst ho; decide)

theorem allTrees_nonrepeating : ∀ t, t ∈ allTrees → nr [] t = true := by
  decide

theorem act_min_cost :
    (∃ t, t ∈ allTrees ∧ solvesAct t ∧ worst t = 1) ∧
    (∀ t, t ∈ allTrees → solvesAct t → 1 ≤ worst t) := by
  decide

theorem identify_min_cost :
    (∃ t, t ∈ allTrees ∧ solvesId t ∧ worst t = 11) ∧
    (∀ t, t ∈ allTrees → solvesId t → 11 ≤ worst t) := by
  decide

theorem act_min_cost_class (t : Tree) (hnr : nr [] t = true) (hs : solvesAct t) :
    1 ≤ worst t := act_min_cost.2 t (allTrees_complete t hnr) hs

theorem identify_min_cost_class (t : Tree) (hnr : nr [] t = true) (hs : solvesId t) :
    11 ≤ worst t := identify_min_cost.2 t (allTrees_complete t hnr) hs

theorem stop_not_acting : ¬ solvesAct Tree.stop := by decide

theorem t2_alone_acting : solvesAct (.run .t2 .stop .stop) ∧ worst (.run .t2 .stop .stop) = 10 := by
  decide

theorem t1_alone_not_identifying : ¬ solvesId (.run .t1 .stop .stop) := by decide

theorem t2_alone_not_identifying : ¬ solvesId (.run .t2 .stop .stop) := by decide

/-! ## Full signature on the fixture -/

def signature (m : Mod) : Bool × Bool := (outcome .t1 m, outcome .t2 m)

theorem full_signature_policy :
    ∃ pi : Bool × Bool → Act3, (∀ d, pi d ∈ Act3.a :: actions) ∧
      ∀ p, p ∈ models → perm p (pi (signature p)) = true := by
  rw [policy_iff_fibers models signature perm actions Act3.a]
  decide

end WitnessedDifference.ActionSufficiency
