import Aleph.«1.1.0.0.23.FeedbackRecordCost»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FeedbackRecordReach.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Feedback with a record: the mass is carried, reachability is one-way and does not terminate

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`,
`lean4/Sixteenth/Reach.lean` (`Step16.mass_le`, `Reach16.mass_le`, `has_term_criterion_fails16`,
`one_way16`, `cycle2_16`, `cycle2_assert16`, `Reach16.unbounded`, `admit_remove_unbounded`,
`result16_iff`, `results_ninth_iff16`, `results_pair16`) and `lean4/Sixteenth/State.lean`
(`add_remove_ne`, `identify_addTerm16`).  The legacy files are over Mathlib `Finset` and
`Classical`; nothing is copied.  The statements are restated on the core state `RSt` of
`WitnessedDifference.FeedbackRecordCost` (imported; its `RSt`, `Step16`, `Reach16`,
`RSt.WF`, `empty16`, `oneTerm16`, `ara16` are not redefined).

Layer: operational specification.  It states reachability facts of a finite change system.  It is
not a formal distinction, a structural obstruction or a performed witnessing.

## Contents

* Mass: `RSt.mass` (assertions plus recorded pairs) never falls along a change or a run.  This is
  `step16_mass_le` and `reach16_mass_le` of the imported module and is cited, not restated; the
  aggregate analogue over totals is `WitnessedDifference.AdmissionCount.every_run_mass_monotone`
  (not imported).  Its use here: `has_term_criterion_fails16`, `one_way16`.
* One-way: `oneTerm16` reaches `ara16` (one `r`-loop) in one change and `ara16` never reaches
  `oneTerm16` (mass 1 against 0), while on the ninth state the removal is a change: the ninth's
  has-a-term reachability criterion fails once the record is present.
* Cycles: every state with a term reaches itself in two changes (`cycle2_term`; route: add a
  term, identify it away); a state with an assertion reaches itself in two changes
  (`cycle2_assert`: remove the head assertion, admission of its leftover).  Hence runs of every even
  length from a state to itself (`cycles16`, `unbounded_term`, `unbounded_assert`) and lengths of
  runs to any reached state are unbounded.  Add-then-remove is not a cycle (`add_remove_ne16`):
  the record remembers.  The empty state has no cycle and is never reached again
  (`no_cycle_at_empty16`, `no_return_to_empty16`).
* Results: `result16_iff` (a state is reached from `empty16` iff well formed) is in the imported
  module and is cited.  New: `results_ninth_iff16` (the ninth's results are exactly the
  empty-record results) and `results_pair16` (any two lists of pairs on the same terms and any
  record on those terms make a result).

## Admissions

* `S0_lean_core_host`: Lean 4.33.0 core only.
* `M3_step_history_dynamics`: states, changes and runs are a step-history system.
* Chosen carrier: the record is a list of pairs; the multiplicity of a pair is its number of
  occurrences (the source's record reading C-R1: a per-pair count carried on the state).  States
  are compared as lists (`DecidableEq`), so cycles return to the state with exactly its lists.
* Chosen typing of admission (the source's fourth kind of assertion addition): `admitLeftover`
  adds an assertion with the precondition that the pair is recorded.  Both are admissions for
  `one_way16`: the mass argument depends on the record count being carried and on the admission
  not creating a recorded pair.
* Chosen reading of identification on the record: the sum reading (every recorded pair kept).
* The two relations are the two-constructor type `Rel` (the source encodes them as `Bool`).

## Restated against the source

* The source's `cycle2_assert16` is for every assertion; on lists the removed atom may not be at
  the head and removal then admission returns the state only up to order (`remove_admit_same` of
  the imported module).  Here the exact return to the same state is stated for a state with an
  assertion by taking the head one: every state with an assertion has a head, so the statement
  covers every such state.
* The source's `cycle2_16` needs `WF`.  Here `cycle2_term` drops it: the add-term route
  (`cycle2_term_route`) needs `WF` (`term_cycle_route_needs_wf`), and the other states with a term
  cycle by the assertion or record routes.  The hypothesis that a term exists is needed:
  `no_cycle_at_empty16`.
* `results_pair16` is stated with the two relations as two lists of pairs on the same terms
  (the source: two multiplicity maps with equal support terms).
* The source's `admit_remove_unbounded` is the case `ara16` of `unbounded_assert` (`ara16_cycles`).
* The source's `Reach16.unbounded` is stated as `unbounded_term` / `unbounded_assert`.

## Left out, open or owed

* `reach16_admit_all` (admitting every leftover reaches an empty-record state), `reach16_swap`
  and `result16_swap` are not carried (the exchange symmetry is `exchange_symmetry` of the
  imported module).
* `results_ninth_iff16` is carried for the ninth state; no claim is made about the order of the
  lists of the ninth state reached.
-/

namespace WitnessedDifference.FeedbackRecordReach

open WitnessedDifference.PairExcessCost
open WitnessedDifference.TwoRelationChangeCost
open WitnessedDifference.FeedbackRecordCost

/-! ## The mass and the one-way fixtures -/

theorem oneTerm16_mass : oneTerm16.mass = 0 := by decide

theorem ara16_mass : ara16.mass = 1 := by decide

/-- `oneTerm16` plus the assertion `0 r 0` is `ara16`. -/
theorem oneTerm16_add : oneTerm16.addAssertion ⟨.r, 0, 0⟩ = ara16 := by decide

/-- On the ninth state the removal of `0 r 0` from `ara` returns the one-term state. -/
theorem ara_remove : (oneTerm.add ⟨.r, 0, 0⟩).remove ⟨.r, 0, 0⟩ = oneTerm := by decide

/-- No run from `ara16` reaches `oneTerm16`: the mass would fall. -/
theorem no_run_ara16_to_oneTerm16 : ∀ k, ¬ Reach16 ara16 oneTerm16 k := by
  intro k h
  have := reach16_mass_le h
  rw [ara16_mass, oneTerm16_mass] at this
  omega

/-- **The has-a-term criterion fails.**  On the ninth state `ara` reaches the one-term state
asserting nothing; with the record it never does. -/
theorem has_term_criterion_fails16 :
    (∃ k, Reach ara16.st oneTerm16.st k) ∧ ∀ k, ¬ Reach16 ara16 oneTerm16 k := by
  refine ⟨⟨1, ?_⟩, no_run_ara16_to_oneTerm16⟩
  have st := Step.remove (oneTerm.add ⟨.r, 0, 0⟩) ⟨.r, 0, 0⟩ (by decide)
  rw [ara_remove] at st
  exact Reach.single st

/-- **One-way.**  `oneTerm16` reaches `ara16` in one change and `ara16` never reaches
`oneTerm16`. -/
theorem one_way16 : Reach16 oneTerm16 ara16 1 ∧ ∀ k, ¬ Reach16 ara16 oneTerm16 k := by
  refine ⟨?_, no_run_ara16_to_oneTerm16⟩
  have st := Step16.addAssertion oneTerm16 ⟨.r, 0, 0⟩ (by decide) (by decide)
  rw [oneTerm16_add] at st
  exact reach16_single st

/-! ## Two-change cycles -/

theorem map_eq_self {α : Type} (f : α → α) :
    ∀ l : List α, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: t, h => by
    rw [List.map_cons, h a List.mem_cons_self,
      map_eq_self f t (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem glue_fresh {n c w : Nat} (hw : w < n) : glue (n + 1) c n w = w := by
  have h1 : w ≠ n := by omega
  have h2 : w ≠ n + 1 - 1 := by omega
  unfold glue
  rw [if_neg h1, if_neg h2]

/-- Adding a term and identifying it with an existing one returns a well-formed state. -/
theorem addTerm_identify (s : RSt) (hw : s.WF) (c : Nat) :
    (s.addTerm).identify c s.st.n = s := by
  obtain ⟨⟨n, A⟩, L⟩ := s
  have hA := hw.1
  have hL := hw.2
  show RSt.mk (St.mk (n + 1 - 1) (A.map (Atom.mapT (glue (n + 1) c n))))
      (L.map (pairGlue (n + 1) c n)) = _
  have e1 : A.map (Atom.mapT (glue (n + 1) c n)) = A :=
    map_eq_self _ A (fun a ha => by
      have h := hA a ha
      show Atom.mk a.q (glue (n + 1) c n a.x) (glue (n + 1) c n a.y) = a
      rw [glue_fresh h.1, glue_fresh h.2])
  have e2 : L.map (pairGlue (n + 1) c n) = L :=
    map_eq_self _ L (fun p hp => by
      have h := hL p hp
      show (glue (n + 1) c n p.1, glue (n + 1) c n p.2) = p
      rw [glue_fresh h.1, glue_fresh h.2])
  rw [e1, e2]
  rfl

/-- The add-term route: a term added, then identified away.  This route returns the state for a
well-formed state with a term. -/
theorem cycle2_term_route {s : RSt} (hw : s.WF) (hn : 0 < s.st.n) : Reach16 s s 2 := by
  have st1 := Step16.addTerm s
  have st2 := Step16.identify s.addTerm 0 s.st.n (by show 0 < s.st.n + 1; omega)
    (by show s.st.n < s.st.n + 1; omega) (by omega)
  rw [addTerm_identify s hw 0] at st2
  exact Reach16.step (reach16_single st1) st2

/-- **A state with an assertion reaches itself in two changes**: the head assertion is removed
and its leftover admitted back. -/
theorem cycle2_assert {n : Nat} {a : Atom} {t : List Atom} {L : List (Nat × Nat)} :
    Reach16 ⟨⟨n, a :: t⟩, L⟩ ⟨⟨n, a :: t⟩, L⟩ 2 := by
  have st1 := Step16.remove (⟨⟨n, a :: t⟩, L⟩ : RSt) a List.mem_cons_self
  have st2 := Step16.admitLeftover ((⟨⟨n, a :: t⟩, L⟩ : RSt).remove a) a.q a.x a.y
    List.mem_cons_self
  have e : ((⟨⟨n, a :: t⟩, L⟩ : RSt).remove a).admitLeftover a.q a.x a.y = ⟨⟨n, a :: t⟩, L⟩ := by
    show RSt.mk (St.mk n (Atom.mk a.q a.x a.y :: del a (a :: t))) (del (a.x, a.y) ((a.x, a.y) :: L)) = _
    rw [del_cons_self, del_cons_self]
  rw [e] at st2
  exact Reach16.step (reach16_single st1) st2

/-- A state with a recorded pair and no assertion: the head pair is turned into an assertion and removed again. -/
theorem cycle2_record {n : Nat} {p : Nat × Nat} {L : List (Nat × Nat)} :
    Reach16 ⟨⟨n, []⟩, p :: L⟩ ⟨⟨n, []⟩, p :: L⟩ 2 := by
  obtain ⟨p1, p2⟩ := p
  have st1 := Step16.admitLeftover (⟨⟨n, []⟩, (p1, p2) :: L⟩ : RSt) .r p1 p2 List.mem_cons_self
  have st2 := Step16.remove ((⟨⟨n, []⟩, (p1, p2) :: L⟩ : RSt).admitLeftover .r p1 p2)
    ⟨.r, p1, p2⟩ List.mem_cons_self
  have e : ((⟨⟨n, []⟩, (p1, p2) :: L⟩ : RSt).admitLeftover .r p1 p2).remove ⟨.r, p1, p2⟩ =
      ⟨⟨n, []⟩, (p1, p2) :: L⟩ := by
    show RSt.mk (St.mk n (del ⟨.r, p1, p2⟩ [⟨.r, p1, p2⟩])) ((p1, p2) :: del (p1, p2) ((p1, p2) :: L)) = _
    rw [del_cons_self, del_cons_self]
  rw [e] at st2
  exact Reach16.step (reach16_single st1) st2

/-- **A state with a term reaches itself in two changes.**  No well-formedness is needed:
a state with an assertion uses `cycle2_assert`, one with only a record uses `cycle2_record`, and
one with neither is well formed and uses the add-term route. -/
theorem cycle2_term {s : RSt} (hn : 0 < s.st.n) : Reach16 s s 2 := by
  obtain ⟨⟨n, A⟩, L⟩ := s
  cases A with
  | cons a t => exact cycle2_assert
  | nil =>
    cases L with
    | nil =>
      exact cycle2_term_route ⟨fun a ha => absurd ha List.not_mem_nil,
        fun p hp => absurd hp List.not_mem_nil⟩ hn
    | cons p L => exact cycle2_record

theorem cycle2_of_assertion {s : RSt} (h : s.st.A ≠ []) : Reach16 s s 2 := by
  obtain ⟨⟨n, A⟩, L⟩ := s
  cases A with
  | nil => exact absurd rfl h
  | cons a t => exact cycle2_assert

/-- Every even length is a run from a state to itself, once there is one two-change cycle. -/
theorem cycles16 {s : RSt} (h : Reach16 s s 2) : ∀ k, Reach16 s s (2 * k)
  | 0 => Reach16.refl s
  | k + 1 => by
    have := reach16_trans (cycles16 h k) h
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    exact this

/-- **Runs are unbounded (term cycle).**  Every run from `s` to `t` of length `j` is matched by
runs of length `2k + j` for every `k`. -/
theorem unbounded_term {s t : RSt} {j : Nat} (hn : 0 < s.st.n)
    (r : Reach16 s t j) (k : Nat) : Reach16 s t (2 * k + j) :=
  reach16_trans (cycles16 (cycle2_term hn) k) r

/-- **Runs are unbounded (assertion cycle).** -/
theorem unbounded_assert {s t : RSt} {j : Nat} (h : s.st.A ≠ [])
    (r : Reach16 s t j) (k : Nat) : Reach16 s t (2 * k + j) :=
  reach16_trans (cycles16 (cycle2_of_assertion h) k) r

/-- `ara16` reaches itself in `2k` changes for every `k`. -/
theorem ara16_cycles (k : Nat) : Reach16 ara16 ara16 (2 * k) :=
  cycles16 (cycle2_of_assertion (by decide)) k

/-- **Add-then-remove is not a cycle**: the record remembers the removed pair. -/
theorem add_remove_ne16 (s : RSt) (a : Atom) : (s.addAssertion a).remove a ≠ s := by
  intro h
  have := congrArg (fun u : RSt => u.L.length) h
  simp only [RSt.remove, RSt.addAssertion, List.length_cons] at this
  omega

/-- The add-term route of `cycle2_term_route` needs `RSt.WF`: on a state that is not well formed
the route returns a different state.  (That state still has a two-change cycle by another
route, `cycle2_assert`; so this fixture is about the route, not about `cycle2_term`.) -/
theorem term_cycle_route_needs_wf :
    ¬ (⟨⟨1, [⟨.r, 1, 1⟩]⟩, []⟩ : RSt).WF ∧
      (RSt.addTerm ⟨⟨1, [⟨.r, 1, 1⟩]⟩, []⟩).identify 0 1 ≠ ⟨⟨1, [⟨.r, 1, 1⟩]⟩, []⟩ := by
  refine ⟨fun h => absurd (h.1 ⟨.r, 1, 1⟩ (by simp)).1 (by decide), by decide⟩

/-! ## The empty state has no cycle and is not returned to -/

theorem step16_n_pos {s t : RSt} (h : Step16 s t) (hn : 0 < s.st.n) : 0 < t.st.n := by
  cases h with
  | addTerm => show 0 < s.st.n + 1; omega
  | addAssertion a hx hy => exact hn
  | remove a h => exact hn
  | admitLeftover q x y h => exact hn
  | identify u v hu hv huv => show 0 < s.st.n - 1; omega

theorem step16_from_empty {t : RSt} (h : Step16 empty16 t) : 0 < t.st.n := by
  cases h with
  | addTerm => decide
  | addAssertion a hx hy => exact absurd hx (Nat.not_lt_zero _)
  | remove a h => exact absurd h List.not_mem_nil
  | admitLeftover q x y h => exact absurd h List.not_mem_nil
  | identify u v hu hv huv => exact absurd hu (Nat.not_lt_zero _)

theorem reach16_from_term {s t : RSt} {k : Nat} (h : Reach16 s t k) (hn : 0 < s.st.n) :
    0 < t.st.n := by
  induction h with
  | refl => exact hn
  | step _ st ih => exact step16_n_pos st ih

/-- A run from the empty state ends at the empty state or at a state with a term. -/
theorem reach16_from_empty {t : RSt} {k : Nat} (h : Reach16 empty16 t k) :
    t = empty16 ∨ 0 < t.st.n := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ st ih =>
    rcases ih with e | hn
    · subst e
      exact Or.inr (step16_from_empty st)
    · exact Or.inr (step16_n_pos st hn)

/-- No state with a term reaches the empty state. -/
theorem no_return_to_empty16 {s : RSt} (hn : 0 < s.st.n) : ∀ k, ¬ Reach16 s empty16 k := by
  intro k h
  exact absurd (reach16_from_term h hn) (by decide)

/-- **The empty state has no cycle**: it reaches itself only in zero changes, so the term
hypothesis of `cycle2_term` is needed. -/
theorem no_cycle_at_empty16 : ∀ k, 0 < k → ¬ Reach16 empty16 empty16 k := by
  intro k hk h
  cases h with
  | refl => omega
  | step r st =>
    rcases reach16_from_empty r with e | hn
    · subst e
      exact absurd (step16_from_empty st) (by decide)
    · exact absurd (step16_n_pos st hn) (by decide)

/-! ## The results -/

theorem ofSt_wf_iff (g : St) : (ofSt g).WF ↔ g.WF :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp List.not_mem_nil⟩⟩

/-- **The ninth's results are exactly the results with an empty record.**  A ninth state is
reached from the empty state by the ninth's changes iff its embedding is reached by the changes
with a record. -/
theorem results_ninth_iff16 (g : St) :
    (∃ k, Reach16 empty16 (ofSt g) k) ↔ ∃ k, Reach empty g k := by
  rw [result16_iff, result_iff]
  exact ofSt_wf_iff g

/-- **Jointly free, with any record.**  Any list of `r` pairs and any list of `s` pairs on the
same `n` terms, with any record on those terms, make a result. -/
theorem results_pair16 {n : Nat} {Pr Ps L : List (Nat × Nat)}
    (hr : ∀ p ∈ Pr, p.1 < n ∧ p.2 < n) (hs : ∀ p ∈ Ps, p.1 < n ∧ p.2 < n)
    (hl : ∀ p ∈ L, p.1 < n ∧ p.2 < n) :
    ∃ k, Reach16 empty16
      ⟨⟨n, Pr.map (fun p => (⟨.r, p.1, p.2⟩ : Atom)) ++ Ps.map (fun p => (⟨.s, p.1, p.2⟩ : Atom))⟩,
        L⟩ k := by
  apply (result16_iff _).2
  refine ⟨?_, hl⟩
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    subst e
    exact hr p hp
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    subst e
    exact hs p hp

/-- A concrete instance: one term, `0 r 0` and `0 s 0` asserted and `(0, 0)` recorded. -/
theorem results_pair16_instance :
    ∃ k, Reach16 empty16 ⟨⟨1, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩, [(0, 0)]⟩ k :=
  results_pair16 (n := 1) (Pr := [(0, 0)]) (Ps := [(0, 0)]) (L := [(0, 0)])
    (by decide) (by decide) (by decide)

end WitnessedDifference.FeedbackRecordReach
