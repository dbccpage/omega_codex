import Aleph.«1.1.0.0.175.TwoRelationChangeCost»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FeedbackRecordCost.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Pair-level feedback cost: a state with a record of leftovers (sixteenth seed)

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`,
`lean4/Sixteenth/State.lean` (`RSt`, the five operations, `potential`, `mass`, `swap`,
`remove_admit_same`, `remove_admit_other_ne`, `remove_admit_other_ne_direct`),
`lean4/Sixteenth/Step.lean` (`Step16`, `Step16.proj`, `Step9.embed`, `Reach16`),
`lean4/Sixteenth/Cost.lean` (`Step16.potential_step`, `Reach16.potential_parity`,
`fewest_changes16`, `no_fall_on_shortest16`, `fewest_changes16_of_empty_record`,
`ninth_cost_fails_off_empty_record`, `admission_costs_three`), `lean4/Sixteenth/Reach.lean`
(`result16_iff`, `result16_swap`) and `lean4/Sixteenth/Compare.lean` (`exchange_symmetry16`).
The legacy files are over Mathlib `Finset`, `Function.update` and `Classical`; nothing is copied.
This module restates the claims on the core carrier of `WitnessedDifference.PairExcessCost`
(the state `St`: `n` terms and a list of atoms) as reused by
`WitnessedDifference.TwoRelationChangeCost` (`IsMin`, `isMin_unique`, `addReach_state`).

Layer: operational specification.  It states an exact change count on a finite change system.
It is not a formal distinction between objects, not a structural obstruction, and not a
performed witnessing.

## The state and the five changes

* `RSt`: a ninth state `st : St` together with a record `L : List (Nat × Nat)` of leftovers.
  The multiplicity of the pair `(x, y)` in the record is `L.count (x, y)`; the record does not
  name a relation.  `RSt.WF`: the ninth state is well formed and every recorded pair is between
  terms that are there.
* `Step16`: `addTerm`, `addAssertion` (a direct assertion of either relation, between present
  terms), `remove` (an asserted atom `x q y` leaves the assertions and `(x, y)` is recorded),
  `admitLeftover q x y` (needs `(x, y)` recorded; adds the assertion `x q y` and lowers the
  record by one), `identify` (the ninth identification on the assertions and the same term
  gluing on the recorded pairs; every pair is kept, so multiplicities add).
  `Reach16 s t k`: a run of `k` changes.
* `potential s = s.st.size + 2 * s.L.length` and `mass s = #assertions + #recorded`.
* `ofSt g` reads a ninth state as a state with an empty record; `empty16` is the beginning.
* `RSt.swap` exchanges the two relations on the assertions and leaves the record.

## Contents

* `step16_proj`, `reach16_proj`: every change of a well-formed state projects to a ninth change
  `PairExcessCost.Step` on the ninth state, an admission to a direct addition.  The target is the
  ninth `Step`, not `AdmissionCount.Step`.  `step_embed`, `addReach_embed`: additions and
  identifications of the ninth embed exactly, a removal embeds into a run to a state with one
  recorded leftover.
* `step16_potential_step`, `reach16_potential_le`, `reach16_potential_parity`: every change moves
  the potential by exactly one (`rise16_potential`: up for a term, a direct assertion and a
  removal; `fall16_potential`: down for an admission and an identification); so the run length
  has the parity of the potential reached (`run_length_parity`).
* `fewest_changes16`: **the minimum.**  Task: reach the well-formed state `g` itself from
  `empty16`.  Comparison class: every `Reach16` run of the five changes.  Cost: the number of
  changes.  Minimum: `g.potential`, attained by `reach16_by_additions` (the ninth additions, then
  an addition and a removal per recorded pair) and bounded below by `fewest_changes16_lower`.
* `no_fall_on_shortest`, `shortest_run_has_no_fall`: a run from `empty16` whose length is the
  potential of its end counts no fall, so it has no admission and no identification
  (`ReachD` counts the falls of a run).
* `admission_not_cheaper`: `ara16` (one term and one assertion) is reached from `empty16` in two
  changes and in no fewer, a four-change route through `leftOne` ends in an admission, and every
  run of length two counts no fall.  The source's prose says "costs three"; its formal statement
  gives 2 versus a four-change route, which is what is carried; "3 versus 1" is the marginal count of the leftover route
  after the term, and `leftOne` itself costs 3 (`size_not_cost_off_empty_record`).
* `size_is_cost_iff_empty_record`, `size_not_cost_off_empty_record`: on a well-formed state the
  ninth size is the fewest changes exactly when the record is empty; the witness `leftOne`
  has size 1 and fewest changes 3.
* `remove_admit_same`, `remove_admit_other_not_start`, `remove_admit_other_not_direct`: removing
  `x q y` and admitting its leftover into `q` returns the state up to the order of the lists
  (`Alike`); admitting into the other relation differs from the start and from the direct
  addition of the other relation's assertion.
* `swap_swap`, `ara16_swap_ne`, `swap_step`, `swap_reach`, `exchange_symmetry`, `potential_swap`, `mass_swap`: exchanging the
  two relations is a symmetry of the changes, of the runs from `empty16`, of the potential and
  of the mass; the record is unchanged.
* `step16_mass_le`, `reach16_mass_le`: no change lowers the mass.
* Negative fixtures: `nonwf_record_not_reached` (a record on terms that are not there is not
  reached, so `fewest_changes16` needs the record clause of `RSt.WF`), `size_not_cost_off_empty_record` (the empty
  record is needed for size to be the cost), `remove_admit_other_not_start` and
  `remove_admit_other_not_direct` (the relation of the admission matters),
  `nonwf_assertion_not_reached` (the assertion clause of `RSt.WF` is needed) and
  `other_direct_needs_membership` (the membership hypothesis of the start-state comparison).

## Admissions

* `S0_lean_core_host`: Lean 4.33.0 core only.
* Chosen carrier (record reading C-R1 of the source: a per-pair count carried on the state):
  the record is a list of pairs; the count of a pair is its number of occurrences, and the
  finite support is the list itself (no `Finset`).  The order of both lists is data: states are
  compared as lists (`DecidableEq`), so the minimum is for reaching the state with exactly those
  lists.  `Alike` compares up to `List.Perm` where the order is not meant.
* Chosen typing of admission (the source's fourth kind of assertion addition): `admitLeftover`
  is a fourth kind of change that adds an assertion, with the precondition that the pair is
  recorded.
* Chosen reading of identification applied to the record: the sum reading, as in
  `TwoRelationChangeCost` (every recorded pair is kept after the gluing, so counts add).
* The two relations are the two-constructor type `Rel` of `PairExcessCost` (the source encodes
  them as `Bool`).
* The cost measure is the number of changes (`Reach16` index); the minimum is `IsMin` of
  `TwoRelationChangeCost`.
* `S5_additive_cost_target` and `M3_step_history_dynamics` are the catalog keys for the
  additive cost target and the step-history dynamics.

## Restated against the source

* The source's `Step16.potential_step` and `Reach16.potential_parity` need `s.WF` because
  multiplicities are `Nat`-valued functions.  On the list carrier the constructors carry the
  membership they need, so the potential statements hold for every state and use no `WF`.
  `RSt.WF` is used only for the projection to the ninth, the preservation of well-formedness
  and the upper bound.
* The source's `remove_admit_same` is an equality of multiplicity functions.  On lists the
  removed atom may not be at the head, so the statement is `Alike`: equal terms, `List.Perm`
  assertions, `List.Perm` record.  The inequalities are stated as `¬ Alike`, which is the
  multiplicity inequality.
* The source's `remove_admit_other_ne` is carried without a hypothesis
  (`remove_admit_other_not_start`).  The source's `remove_admit_other_ne_direct` compares with the
  direct addition after the removal: `remove_admit_other_not_direct_after`, no hypothesis.  The
  statement `remove_admit_other_not_direct` compares with the direct addition to the start state
  instead and needs `a ∈ s.st.A` (`other_direct_needs_membership`); it is an extra statement.
* The source counts falls with `Rise16`/`Fall16` and `ReachD`; the same split is used here.
* The source's `fewest_changes16_of_empty_record` states the ninth size for states with an empty
  record; here the same is stated as an iff over all well-formed states
  (`size_is_cost_iff_empty_record`), which is stronger.
* The mass is the number of assertions plus the number of recorded pairs; the source's mass
  is the two totals plus the record total, the same count.

## Left out, open or owed

* A map from `RSt` to the aggregate totals of `WitnessedDifference.AdmissionCount` (and that
  module's `Step` and `potential_is_exact_aggregate_minimum`) is not carried: the source projects
  to the ninth `Step9`, not to `AdmissionCount.Step`, and the totals map is new mathematics.
  `AdmissionCount` is not imported.
* The source's reachability results after the minimum (`has_term_criterion_fails16`,
  `one_way16`, cycles, `admit_remove_unbounded`, `reach16_admit_all`, `results_pair16`,
  `reach16_empty_iff`, `first_change_adds_term16`, `identify_addTerm16`) are not carried here.
* The source's `clearing_is_a_kind16`, `admitted_leftover_is_the_assertion`,
  `record_moved_only_by_removal_and_admission` and `twoBoth16` are not carried.
-/

namespace WitnessedDifference.FeedbackRecordCost

open WitnessedDifference.PairExcessCost
open WitnessedDifference.TwoRelationChangeCost

/-! ## The state and its operations -/

/-- A ninth state with a record of leftovers: the pairs that were removed and not admitted,
listed with multiplicity. -/
structure RSt where
  st : St
  L : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Where the pair `p` goes when `u` and `v` are identified in a state with `n` terms. -/
def pairGlue (n u v : Nat) (p : Nat × Nat) : Nat × Nat := (glue n u v p.1, glue n u v p.2)

namespace RSt

/-- The ninth state is well formed and every recorded pair is between terms that are there. -/
def WF (s : RSt) : Prop := s.st.WF ∧ ∀ p ∈ s.L, p.1 < s.st.n ∧ p.2 < s.st.n

/-- A term: the record stays. -/
def addTerm (s : RSt) : RSt := ⟨s.st.addTerm, s.L⟩

/-- A direct assertion: the record stays. -/
def addAssertion (s : RSt) (a : Atom) : RSt := ⟨s.st.add a, s.L⟩

/-- A removal: the atom leaves the assertions and its pair is recorded. -/
def remove (s : RSt) (a : Atom) : RSt := ⟨s.st.remove a, (a.x, a.y) :: s.L⟩

/-- An admission: the assertion `x q y` is added and one recorded `(x, y)` is lowered. -/
def admitLeftover (s : RSt) (q : Rel) (x y : Nat) : RSt :=
  ⟨s.st.add ⟨q, x, y⟩, del (x, y) s.L⟩

/-- An identification of two terms in the assertions and in the record. -/
def identify (s : RSt) (u v : Nat) : RSt :=
  ⟨s.st.identify u v, s.L.map (pairGlue s.st.n u v)⟩

/-- The ninth size plus twice the number of recorded leftovers. -/
def potential (s : RSt) : Nat := s.st.size + 2 * s.L.length

/-- The number of assertions plus the number of recorded leftovers. -/
def mass (s : RSt) : Nat := s.st.A.length + s.L.length

/-- Exchange of the two relations on the assertions; the record names no relation. -/
def swap (s : RSt) : RSt := ⟨⟨s.st.n, s.st.A.map Atom.partner⟩, s.L⟩

end RSt

/-- A ninth state read as a state with an empty record. -/
def ofSt (g : St) : RSt := ⟨g, []⟩

/-- What is given: no terms, nothing asserted, nothing recorded. -/
def empty16 : RSt := ofSt empty

/-- One change of the sixteenth seed. -/
inductive Step16 : RSt → RSt → Prop
  | addTerm (s : RSt) : Step16 s s.addTerm
  | addAssertion (s : RSt) (a : Atom) (hx : a.x < s.st.n) (hy : a.y < s.st.n) :
      Step16 s (s.addAssertion a)
  | remove (s : RSt) (a : Atom) (h : a ∈ s.st.A) : Step16 s (s.remove a)
  | admitLeftover (s : RSt) (q : Rel) (x y : Nat) (h : (x, y) ∈ s.L) :
      Step16 s (s.admitLeftover q x y)
  | identify (s : RSt) (u v : Nat) (hu : u < s.st.n) (hv : v < s.st.n) (huv : u ≠ v) :
      Step16 s (s.identify u v)

/-- `Reach16 s t k`: `t` is reached from `s` by `k` changes. -/
inductive Reach16 : RSt → RSt → Nat → Prop
  | refl (s : RSt) : Reach16 s s 0
  | step {s t u : RSt} {k : Nat} : Reach16 s t k → Step16 t u → Reach16 s u (k + 1)

theorem reach16_trans {s t u : RSt} {j k : Nat} (h1 : Reach16 s t j) (h2 : Reach16 t u k) :
    Reach16 s u (j + k) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact Reach16.step ih st

theorem reach16_single {s t : RSt} (h : Step16 s t) : Reach16 s t 1 :=
  Reach16.step (Reach16.refl s) h

/-! ## Projection to the ninth state -/

/-- **Every change projects to a ninth change** on the ninth state; an admission becomes the
direct addition of its assertion. -/
theorem step16_proj {s t : RSt} (h : Step16 s t) (hw : s.WF) : Step s.st t.st := by
  cases h with
  | addTerm => exact Step.addTerm s.st
  | addAssertion a hx hy => exact Step.add s.st a hx hy
  | remove a h => exact Step.remove s.st a h
  | admitLeftover q x y h =>
    have hb := hw.2 (x, y) h
    exact Step.add s.st ⟨q, x, y⟩ hb.1 hb.2
  | identify u v hu hv huv => exact Step.identify s.st u v hu hv huv

/-- Every change keeps well-formedness. -/
theorem step16_wf {s t : RSt} (h : Step16 s t) (hw : s.WF) : t.WF := by
  refine ⟨(step16_proj h hw).wf hw.1, ?_⟩
  cases h with
  | addTerm =>
    intro p hp
    have := hw.2 p hp
    exact ⟨by show p.1 < s.st.n + 1; omega, by show p.2 < s.st.n + 1; omega⟩
  | addAssertion a hx hy => exact hw.2
  | remove a h =>
    intro p hp
    rcases List.mem_cons.1 hp with e | hp'
    · subst e
      exact hw.1 a h
    · exact hw.2 p hp'
  | admitLeftover q x y h => exact fun p hp => hw.2 p (mem_of_mem_del hp)
  | identify u v hu hv huv =>
    intro p hp
    obtain ⟨c, hc, e⟩ := List.mem_map.1 hp
    subst e
    have hb := hw.2 c hc
    exact ⟨glue_lt hu hv huv hb.1, glue_lt hu hv huv hb.2⟩

theorem reach16_wf {s t : RSt} {k : Nat} (h : Reach16 s t k) (hw : s.WF) : t.WF := by
  induction h with
  | refl => exact hw
  | step _ st ih => exact step16_wf st ih

/-- Every run projects to a ninth run of the same length. -/
theorem reach16_proj {s t : RSt} {k : Nat} (h : Reach16 s t k) (hw : s.WF) :
    Reach s.st t.st k := by
  induction h with
  | refl => exact Reach.refl _
  | step r st ih => exact Reach.step ih (step16_proj st (reach16_wf r hw))

/-- An addition of the ninth is a change of the sixteenth on the embedded states. -/
theorem addStep_embed {G H : St} (h : AddStep G H) : Step16 (ofSt G) (ofSt H) := by
  cases h with
  | addTerm => exact Step16.addTerm (ofSt G)
  | add a hx hy => exact Step16.addAssertion (ofSt G) a hx hy

theorem addReach_embed {G H : St} {k : Nat} (h : AddReach G H k) :
    Reach16 (ofSt G) (ofSt H) k := by
  induction h with
  | refl => exact Reach16.refl _
  | step _ st ih => exact Reach16.step ih (addStep_embed st)

/-- Every ninth change embeds: an addition or an identification exactly, a removal into a state
carrying one recorded leftover. -/
theorem step_embed {G H : St} (h : Step G H) :
    Step16 (ofSt G) (ofSt H) ∨ ∃ t : RSt, Step16 (ofSt G) t ∧ t.st = H ∧ t.L.length = 1 := by
  cases h with
  | addTerm => exact Or.inl (Step16.addTerm (ofSt G))
  | add a hx hy => exact Or.inl (Step16.addAssertion (ofSt G) a hx hy)
  | remove a h => exact Or.inr ⟨_, Step16.remove (ofSt G) a h, rfl, rfl⟩
  | identify u v hu hv huv => exact Or.inl (Step16.identify (ofSt G) u v hu hv huv)

/-! ## Every change moves the potential by one -/

/-- Changes that raise the potential: a term, a direct assertion, a removal. -/
inductive Rise16 : RSt → RSt → Prop
  | addTerm (s : RSt) : Rise16 s s.addTerm
  | addAssertion (s : RSt) (a : Atom) (hx : a.x < s.st.n) (hy : a.y < s.st.n) :
      Rise16 s (s.addAssertion a)
  | remove (s : RSt) (a : Atom) (h : a ∈ s.st.A) : Rise16 s (s.remove a)

/-- Changes that lower the potential: an admission, an identification. -/
inductive Fall16 : RSt → RSt → Prop
  | admitLeftover (s : RSt) (q : Rel) (x y : Nat) (h : (x, y) ∈ s.L) :
      Fall16 s (s.admitLeftover q x y)
  | identify (s : RSt) (u v : Nat) (hu : u < s.st.n) (hv : v < s.st.n) (huv : u ≠ v) :
      Fall16 s (s.identify u v)

theorem rise16_step {s t : RSt} (h : Rise16 s t) : Step16 s t := by
  cases h with
  | addTerm => exact Step16.addTerm s
  | addAssertion a hx hy => exact Step16.addAssertion s a hx hy
  | remove a h => exact Step16.remove s a h

theorem fall16_step {s t : RSt} (h : Fall16 s t) : Step16 s t := by
  cases h with
  | admitLeftover q x y h => exact Step16.admitLeftover s q x y h
  | identify u v hu hv huv => exact Step16.identify s u v hu hv huv

theorem step16_rise_or_fall {s t : RSt} (h : Step16 s t) : Rise16 s t ∨ Fall16 s t := by
  cases h with
  | addTerm => exact Or.inl (Rise16.addTerm s)
  | addAssertion a hx hy => exact Or.inl (Rise16.addAssertion s a hx hy)
  | remove a h => exact Or.inl (Rise16.remove s a h)
  | admitLeftover q x y h => exact Or.inr (Fall16.admitLeftover s q x y h)
  | identify u v hu hv huv => exact Or.inr (Fall16.identify s u v hu hv huv)

/-- A rise raises the potential by exactly one. -/
theorem rise16_potential {s t : RSt} (h : Rise16 s t) : t.potential = s.potential + 1 := by
  cases h with
  | addTerm => simp [RSt.potential, RSt.addTerm, St.size, St.addTerm]; omega
  | addAssertion a hx hy => simp [RSt.potential, RSt.addAssertion, St.size, St.add]; omega
  | remove a h =>
    have := length_del h
    simp only [RSt.potential, RSt.remove, St.size, St.remove, List.length_cons]
    omega

/-- A fall lowers the potential by exactly one. -/
theorem fall16_potential {s t : RSt} (h : Fall16 s t) : t.potential + 1 = s.potential := by
  cases h with
  | admitLeftover q x y h =>
    have := length_del h
    simp only [RSt.potential, RSt.admitLeftover, St.size, St.add, List.length_cons]
    omega
  | identify u v hu hv huv =>
    simp only [RSt.potential, RSt.identify, St.size, St.identify, List.length_map]
    omega

/-- **Every change moves the potential by exactly one**, up or down. -/
theorem step16_potential_step {s t : RSt} (h : Step16 s t) :
    t.potential = s.potential + 1 ∨ t.potential + 1 = s.potential := by
  rcases step16_rise_or_fall h with r | f
  · exact Or.inl (rise16_potential r)
  · exact Or.inr (fall16_potential f)

theorem reach16_potential_le {s t : RSt} {k : Nat} (h : Reach16 s t k) :
    t.potential ≤ s.potential + k := by
  induction h with
  | refl => omega
  | step _ st ih => rcases step16_potential_step st with e | e <;> omega

/-- The potentials of the ends and the length of a run add to an even number. -/
theorem reach16_potential_parity {s t : RSt} {k : Nat} (h : Reach16 s t k) :
    (s.potential + t.potential + k) % 2 = 0 := by
  induction h with
  | refl => omega
  | step _ st ih => rcases step16_potential_step st with e | e <;> omega

theorem empty16_potential : empty16.potential = 0 := rfl

/-- Every run from the empty state has the parity of the potential it reaches. -/
theorem run_length_parity {g : RSt} {k : Nat} (h : Reach16 empty16 g k) :
    (g.potential + k) % 2 = 0 := by
  have := reach16_potential_parity h
  rw [empty16_potential] at this
  omega

/-- Lower bound: a state reached from the empty state in `k` changes has potential at most `k`. -/
theorem fewest_changes16_lower {g : RSt} {k : Nat} (h : Reach16 empty16 g k) :
    g.potential ≤ k := by
  have := reach16_potential_le h
  rw [empty16_potential] at this
  omega

/-! ## The minimum -/

/-- From the ninth state with an empty record, a recorded list is reached in twice its length:
an addition and a removal per recorded pair. -/
theorem reach16_record (G : St) :
    ∀ L : List (Nat × Nat), (∀ p ∈ L, p.1 < G.n ∧ p.2 < G.n) →
      Reach16 (ofSt G) ⟨G, L⟩ (2 * L.length)
  | [], _ => Reach16.refl _
  | p :: L, h => by
    have ih := reach16_record G L (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    have st1 := Step16.addAssertion (⟨G, L⟩ : RSt) ⟨.r, p.1, p.2⟩ hp.1 hp.2
    have st2 := Step16.remove ((⟨G, L⟩ : RSt).addAssertion ⟨.r, p.1, p.2⟩) ⟨.r, p.1, p.2⟩
      List.mem_cons_self
    have e : ((⟨G, L⟩ : RSt).addAssertion ⟨.r, p.1, p.2⟩).remove ⟨.r, p.1, p.2⟩ =
        ⟨G, p :: L⟩ := by
      show RSt.mk (St.mk G.n (del ⟨.r, p.1, p.2⟩ (⟨.r, p.1, p.2⟩ :: G.A))) ((p.1, p.2) :: L) = _
      rw [del_cons_self]
    rw [e] at st2
    have := Reach16.step (Reach16.step ih st1) st2
    have e2 : 2 * (p :: L).length = 2 * L.length + 1 + 1 := by simp only [List.length_cons]; omega
    rw [e2]
    exact this

/-- Upper bound: every well-formed state is reached from the empty state in exactly its
potential: the ninth additions, then an addition and a removal per recorded pair. -/
theorem reach16_by_additions {g : RSt} (hw : g.WF) : Reach16 empty16 g g.potential := by
  have r1 := addReach_embed (addReach_state hw.1)
  have r2 := reach16_record g.st g.L hw.2
  exact reach16_trans r1 r2

/-- **Fewest changes = potential.**  Task: reach the well-formed state `g` itself from `empty16`.
Comparison class: every `Reach16` run of the five changes.  Cost: the number of changes.
Minimum: `g.potential`. -/
theorem fewest_changes16 {g : RSt} (hw : g.WF) : IsMin (Reach16 empty16 g) g.potential :=
  ⟨reach16_by_additions hw, fun _ r => fewest_changes16_lower r⟩

/-- The states reached from the empty state are exactly the well-formed ones. -/
theorem result16_iff (g : RSt) : (∃ k, Reach16 empty16 g k) ↔ g.WF :=
  ⟨fun ⟨_, r⟩ => reach16_wf r ⟨empty_wf, fun _ h => absurd h List.not_mem_nil⟩,
    fun hw => ⟨_, reach16_by_additions hw⟩⟩

/-! ## No shortest run falls -/

/-- `ReachD s t k d`: a run of `k` changes of which `d` are falls (admissions or
identifications). -/
inductive ReachD : RSt → RSt → Nat → Nat → Prop
  | refl (s : RSt) : ReachD s s 0 0
  | rise {s t u : RSt} {k d : Nat} : ReachD s t k d → Rise16 t u → ReachD s u (k + 1) d
  | fall {s t u : RSt} {k d : Nat} : ReachD s t k d → Fall16 t u → ReachD s u (k + 1) (d + 1)

theorem reachD_reach {s t : RSt} {k d : Nat} (h : ReachD s t k d) : Reach16 s t k := by
  induction h with
  | refl => exact Reach16.refl _
  | rise _ st ih => exact Reach16.step ih (rise16_step st)
  | fall _ st ih => exact Reach16.step ih (fall16_step st)

theorem reach_reachD {s t : RSt} {k : Nat} (h : Reach16 s t k) : ∃ d, ReachD s t k d := by
  induction h with
  | refl => exact ⟨0, ReachD.refl _⟩
  | step _ st ih =>
    obtain ⟨d, hd⟩ := ih
    rcases step16_rise_or_fall st with r | f
    · exact ⟨d, ReachD.rise hd r⟩
    · exact ⟨d + 1, ReachD.fall hd f⟩

/-- The potential reached is the start's plus the length minus twice the falls. -/
theorem reachD_potential {s t : RSt} {k d : Nat} (h : ReachD s t k d) :
    t.potential + 2 * d = s.potential + k := by
  induction h with
  | refl => omega
  | rise _ st ih =>
    have := rise16_potential st
    omega
  | fall _ st ih =>
    have := fall16_potential st
    omega

/-- **No shortest run falls.**  A run from the empty state whose length is the potential of its
end counts no fall: it has no admission and no identification. -/
theorem no_fall_on_shortest {g : RSt} {k d : Nat} (h : ReachD empty16 g k d)
    (hk : k = g.potential) : d = 0 := by
  have := reachD_potential h
  rw [empty16_potential] at this
  omega

/-- Every run from the empty state of length the potential reached is a run with no fall. -/
theorem shortest_run_has_no_fall {g : RSt} {k : Nat} (h : Reach16 empty16 g k)
    (hk : k = g.potential) : ReachD empty16 g k 0 := by
  obtain ⟨d, hd⟩ := reach_reachD h
  have := no_fall_on_shortest hd hk
  subst this
  exact hd

/-! ## The one-term fixtures -/

/-- One term, nothing asserted, nothing recorded. -/
def oneTerm16 : RSt := ofSt oneTerm

/-- One term with one assertion `0 r 0`, nothing recorded. -/
def ara16 : RSt := ofSt (oneTerm.add ⟨.r, 0, 0⟩)

/-- One term, nothing asserted, one leftover `(0, 0)` recorded. -/
def leftOne : RSt := ⟨oneTerm, [(0, 0)]⟩

theorem leftOne_wf : leftOne.WF := by
  refine ⟨fun a ha => absurd ha List.not_mem_nil, ?_⟩
  intro p hp
  simp only [leftOne, List.mem_singleton] at hp
  subst hp
  decide

theorem ara16_wf : ara16.WF := by
  refine ⟨?_, fun _ hp => absurd hp List.not_mem_nil⟩
  intro a ha
  simp only [ara16, ofSt, oneTerm, St.add, List.mem_singleton] at ha
  subst ha
  decide

theorem leftOne_potential : leftOne.potential = 3 := by decide

theorem ara16_potential : ara16.potential = 2 := by decide

/-- Admitting the leftover of `leftOne` into `r` gives `ara16`. -/
theorem leftOne_admit : leftOne.admitLeftover .r 0 0 = ara16 := by decide

/-- **A state reached through a leftover is not cheaper.**  `ara16` is reached from the empty
state in two changes and in no fewer; the four-change route through `leftOne` (a term, the
assertion, its removal, its admission) exists; every run of length two counts no fall.  The
source's "costs three" is not stated. -/
theorem admission_not_cheaper :
    IsMin (Reach16 empty16 ara16) 2 ∧
      (Reach16 empty16 leftOne 3 ∧ Step16 leftOne ara16 ∧ Reach16 empty16 ara16 4) ∧
      ∀ k d, ReachD empty16 ara16 k d → k = 2 → d = 0 := by
  have h := fewest_changes16 ara16_wf
  have h3 := fewest_changes16 leftOne_wf
  rw [ara16_potential] at h
  rw [leftOne_potential] at h3
  have st : Step16 leftOne ara16 := by
    have := Step16.admitLeftover leftOne .r 0 0 (by simp [leftOne])
    rw [leftOne_admit] at this
    exact this
  refine ⟨h, ⟨h3.1, st, Reach16.step h3.1 st⟩, ?_⟩
  intro k d hd hk
  exact no_fall_on_shortest hd (by rw [hk, ara16_potential])

/-- Every run from the empty state to `ara16` has even length (the parity of the potential 2),
so no run of length 3 reaches it. -/
theorem ara16_even_runs : ∀ k, Reach16 empty16 ara16 k → k % 2 = 0 := by
  intro k r
  have := run_length_parity r
  rw [ara16_potential] at this
  omega

/-- On a state with an empty record the potential is the ninth size. -/
theorem potential_of_empty_record {s : RSt} (h : s.L = []) : s.potential = s.st.size := by
  simp [RSt.potential, h]

/-- **Size is the fewest changes exactly on empty-record results.**  For a well-formed state the
ninth size is the minimum number of changes iff the record is empty. -/
theorem size_is_cost_iff_empty_record {s : RSt} (hw : s.WF) :
    IsMin (Reach16 empty16 s) s.st.size ↔ s.L = [] := by
  constructor
  · intro h
    have e := isMin_unique h (fewest_changes16 hw)
    have : s.L.length = 0 := by
      simp only [RSt.potential] at e
      omega
    cases hL : s.L with
    | nil => rfl
    | cons p t => rw [hL] at this; simp at this
  · intro h
    have := fewest_changes16 hw
    rw [potential_of_empty_record h] at this
    exact this

/-- **Size is not the cost off the empty record.**  The one-term state with one recorded
leftover has ninth size 1 and fewest changes 3. -/
theorem size_not_cost_off_empty_record :
    leftOne.st.size = 1 ∧ IsMin (Reach16 empty16 leftOne) 3 ∧
      ¬ IsMin (Reach16 empty16 leftOne) leftOne.st.size := by
  have h := fewest_changes16 leftOne_wf
  rw [leftOne_potential] at h
  refine ⟨by decide, h, fun hm => ?_⟩
  have := isMin_unique hm h
  revert this
  decide

/-- A record on terms that are not there is not reached: `fewest_changes16` needs `RSt.WF`. -/
theorem nonwf_record_not_reached :
    ¬ (⟨empty, [(0, 0)]⟩ : RSt).WF ∧ ¬ ∃ k, Reach16 empty16 ⟨empty, [(0, 0)]⟩ k := by
  have hn : ¬ (⟨empty, [(0, 0)]⟩ : RSt).WF := by
    intro h
    have := (h.2 (0, 0) (by simp)).1
    exact absurd this (by decide)
  exact ⟨hn, fun h => hn ((result16_iff _).1 h)⟩

/-- The assertion clause of `RSt.WF` is needed as well: with an empty record and the assertion
`0 r 0` on no term, the state is not reached, so the right side of `size_is_cost_iff_empty_record`
holds and its left side fails without `RSt.WF`. -/
theorem nonwf_assertion_not_reached :
    ¬ (⟨⟨0, [⟨.r, 0, 0⟩]⟩, []⟩ : RSt).WF ∧ (⟨⟨0, [⟨.r, 0, 0⟩]⟩, []⟩ : RSt).L = [] ∧
      ¬ IsMin (Reach16 empty16 ⟨⟨0, [⟨.r, 0, 0⟩]⟩, []⟩) (⟨⟨0, [⟨.r, 0, 0⟩]⟩, []⟩ : RSt).st.size := by
  have hn : ¬ (⟨⟨0, [⟨.r, 0, 0⟩]⟩, []⟩ : RSt).WF := by
    intro h
    exact absurd (h.1 ⟨.r, 0, 0⟩ (by simp)).1 (by decide)
  refine ⟨hn, rfl, fun hm => hn ((result16_iff _).1 ⟨_, hm.1⟩)⟩

/-! ## Remove, then admission -/

/-- The same terms, the same assertions and records up to `List.Perm`: the order of the lists is
not meant. -/
def Alike (s t : RSt) : Prop := s.st.n = t.st.n ∧ s.st.A.Perm t.st.A ∧ s.L.Perm t.L

/-- **Remove, then admission into the same relation is the identity** up to order: removing the
asserted `x q y` and admitting its leftover into `q` gives the state back. -/
theorem remove_admit_same (s : RSt) {a : Atom} (h : a ∈ s.st.A) :
    Alike ((s.remove a).admitLeftover a.q a.x a.y) s := by
  refine ⟨rfl, ?_, ?_⟩
  · show (⟨a.q, a.x, a.y⟩ :: del a s.st.A).Perm s.st.A
    exact (perm_cons_del h).symm
  · show (del (a.x, a.y) ((a.x, a.y) :: s.L)).Perm s.L
    rw [del_cons_self]

/-- Admitting into the other relation differs from the start (no membership hypothesis: the
other relation's atom occurs once more). -/
theorem remove_admit_other_not_start (s : RSt) (a : Atom) :
    ¬ Alike ((s.remove a).admitLeftover a.q.other a.x a.y) s := by
  intro hal
  have hc := hal.2.1.count_eq ⟨a.q.other, a.x, a.y⟩
  have hne : (⟨a.q.other, a.x, a.y⟩ : Atom) ≠ a := fun e => Rel.other_ne a.q (congrArg Atom.q e)
  have e1 : ((⟨a.q.other, a.x, a.y⟩ : Atom) :: del a s.st.A).count ⟨a.q.other, a.x, a.y⟩
      = s.st.A.count ⟨a.q.other, a.x, a.y⟩ + 1 := by
    rw [count_cons_same, count_del_ne _ hne]
  have e2 : ((s.remove a).admitLeftover a.q.other a.x a.y).st.A.count ⟨a.q.other, a.x, a.y⟩
      = s.st.A.count ⟨a.q.other, a.x, a.y⟩ + 1 := e1
  omega

/-- Admitting into the other relation differs from the direct addition of that assertion to the
start state (this comparator needs `a ∈ s.st.A`, see `other_direct_needs_membership`).  The
source compares with the direct addition after the removal: `remove_admit_other_not_direct_after`. -/
theorem remove_admit_other_not_direct (s : RSt) {a : Atom} (h : a ∈ s.st.A) :
    ¬ Alike ((s.remove a).admitLeftover a.q.other a.x a.y)
      (s.addAssertion ⟨a.q.other, a.x, a.y⟩) := by
  intro hal
  have hc := hal.2.1.count_eq a
  have hne : (⟨a.q.other, a.x, a.y⟩ : Atom) ≠ a := fun e => Rel.other_ne a.q (congrArg Atom.q e)
  have e1 : ((⟨a.q.other, a.x, a.y⟩ : Atom) :: del a s.st.A).count a = s.st.A.count a - 1 := by
    rw [count_cons_diff _ hne, count_del_self]
  have e2 : ((⟨a.q.other, a.x, a.y⟩ : Atom) :: s.st.A).count a = s.st.A.count a := by
    rw [count_cons_diff _ hne]
  have h1 : ((s.remove a).admitLeftover a.q.other a.x a.y).st.A.count a = s.st.A.count a - 1 := e1
  have h2 : (s.addAssertion ⟨a.q.other, a.x, a.y⟩).st.A.count a = s.st.A.count a := e2
  have := count_pos_of_mem h
  omega

/-- The source's comparator: admitting into the other relation differs from the direct addition of
that assertion after the removal; the records differ by one leftover.  No hypothesis. -/
theorem remove_admit_other_not_direct_after (s : RSt) (a : Atom) :
    ¬ Alike ((s.remove a).admitLeftover a.q.other a.x a.y)
      ((s.remove a).addAssertion ⟨a.q.other, a.x, a.y⟩) := by
  intro hal
  have h1 := hal.2.2.length_eq
  have h2 : ((s.remove a).admitLeftover a.q.other a.x a.y).L = s.L := by
    show del (a.x, a.y) ((a.x, a.y) :: s.L) = s.L
    rw [del_cons_self]
  have h3 : ((s.remove a).addAssertion ⟨a.q.other, a.x, a.y⟩).L = (a.x, a.y) :: s.L := rfl
  rw [h2, h3] at h1
  simp only [List.length_cons] at h1
  omega

/-- The membership hypothesis of `remove_admit_other_not_direct` is needed: for an atom not
asserted, the two sides are `Alike`. -/
theorem other_direct_needs_membership :
    ∃ (s : RSt) (a : Atom), a ∉ s.st.A ∧
      Alike ((s.remove a).admitLeftover a.q.other a.x a.y)
        (s.addAssertion ⟨a.q.other, a.x, a.y⟩) :=
  ⟨⟨empty, []⟩, ⟨.r, 0, 0⟩, by simp [empty], rfl, List.Perm.refl _, List.Perm.refl _⟩

/-! ## Exchange of the two relations -/

theorem map_partner_del (a : Atom) :
    ∀ A : List Atom, (del a A).map Atom.partner = del a.partner (A.map Atom.partner)
  | [] => rfl
  | b :: t => by
    by_cases hb : b = a
    · subst hb
      rw [del_cons_self, List.map_cons, del_cons_self]
    · have hp : b.partner ≠ a.partner := fun e => hb (Atom.partner_inj e)
      rw [del_cons_ne _ hb, List.map_cons, List.map_cons, del_cons_ne _ hp, map_partner_del a t]

/-- Exchange of the two relations is a symmetry of the changes. -/
theorem swap_step {s t : RSt} (h : Step16 s t) : Step16 s.swap t.swap := by
  cases h with
  | addTerm => exact Step16.addTerm s.swap
  | addAssertion a hx hy => exact Step16.addAssertion s.swap a.partner hx hy
  | remove a h =>
    have := Step16.remove s.swap a.partner (List.mem_map.2 ⟨a, h, rfl⟩)
    have e : s.swap.remove a.partner = (s.remove a).swap := by
      show RSt.mk (St.mk s.st.n (del a.partner (s.st.A.map Atom.partner))) ((a.x, a.y) :: s.L) =
        RSt.mk (St.mk s.st.n ((del a s.st.A).map Atom.partner)) ((a.x, a.y) :: s.L)
      rw [map_partner_del]
    rw [e] at this
    exact this
  | admitLeftover q x y h => exact Step16.admitLeftover s.swap q.other x y h
  | identify u v hu hv huv =>
    have := Step16.identify s.swap u v hu hv huv
    have e : s.swap.identify u v = (s.identify u v).swap := by
      show RSt.mk (St.mk (s.st.n - 1) ((s.st.A.map Atom.partner).map (Atom.mapT (glue s.st.n u v))))
          (s.L.map (pairGlue s.st.n u v)) =
        RSt.mk (St.mk (s.st.n - 1) ((s.st.A.map (Atom.mapT (glue s.st.n u v))).map Atom.partner))
          (s.L.map (pairGlue s.st.n u v))
      rw [List.map_map, List.map_map]
      congr 3
    rw [e] at this
    exact this

theorem swap_reach {s t : RSt} {k : Nat} (h : Reach16 s t k) : Reach16 s.swap t.swap k := by
  induction h with
  | refl => exact Reach16.refl _
  | step _ st ih => exact Reach16.step ih (swap_step st)

theorem swap_swap (s : RSt) : s.swap.swap = s := by
  cases s with
  | mk g L =>
    cases g with
    | mk n A =>
      show RSt.mk (St.mk n ((A.map Atom.partner).map Atom.partner)) L = _
      rw [List.map_map]
      have : (Atom.partner ∘ Atom.partner) = id := funext Atom.partner_partner
      rw [this, List.map_id]

/-- The exchange moves something: `ara16` is not its own exchange. -/
theorem ara16_swap_ne : ara16.swap ≠ ara16 := by decide

theorem potential_swap (s : RSt) : s.swap.potential = s.potential := by
  simp [RSt.potential, RSt.swap, St.size]

theorem mass_swap (s : RSt) : s.swap.mass = s.mass := by
  simp [RSt.mass, RSt.swap]

/-- **Exchange of the relations is a symmetry** of the runs from the empty state, of the potential
and of the mass; the record is unchanged. -/
theorem exchange_symmetry {g : RSt} {k : Nat} (h : Reach16 empty16 g k) :
    Reach16 empty16 g.swap k ∧ g.swap.potential = g.potential ∧ g.swap.mass = g.mass ∧
      g.swap.L = g.L :=
  ⟨swap_reach h, potential_swap g, mass_swap g, rfl⟩

/-! ## The mass -/

/-- No change lowers the mass. -/
theorem step16_mass_le {s t : RSt} (h : Step16 s t) : s.mass ≤ t.mass := by
  cases h with
  | addTerm => exact Nat.le_refl _
  | addAssertion a hx hy => simp [RSt.mass, RSt.addAssertion, St.add]
  | remove a h =>
    have := length_del h
    simp only [RSt.mass, RSt.remove, St.remove, List.length_cons]
    omega
  | admitLeftover q x y h =>
    have := length_del h
    simp only [RSt.mass, RSt.admitLeftover, St.add, List.length_cons]
    omega
  | identify u v hu hv huv => simp [RSt.mass, RSt.identify, St.identify]

theorem reach16_mass_le {s t : RSt} {k : Nat} (h : Reach16 s t k) : s.mass ≤ t.mass := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ st ih => exact Nat.le_trans ih (step16_mass_le st)

end WitnessedDifference.FeedbackRecordCost
