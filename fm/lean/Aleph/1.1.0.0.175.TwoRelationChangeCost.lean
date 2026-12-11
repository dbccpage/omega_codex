import Aleph.«1.1.0.0.134.PairExcessCost»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/TwoRelationChangeCost.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Two relations from nothing: the fewest changes to a state is its size

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`,
`lean4/Ninth/State.lean` (`NDSt`, `NDSt.size`, `size9_eq`), `lean4/Ninth/Step.lean`
(`Step9`, `Reach9`, `first_change_adds_term9`), `lean4/Ninth/Cost.lean`
(`Step9.size_step`, `Reach9.size_parity`, `fewest_changes9`, `reach9_by_additions`,
`fewest_changes9_lower`, `shortest_are_additions9`, `cost_adds_up9`,
`cost_adds_up9_swapped`, `cost_not_sum_of_parts9`, `one_term_parts9`),
`lean4/Ninth/Reach.lean` (`result9_iff`, `empty9_is_a_result`, `results_pair9`) and
`lean4/Eighth/Cost.lean`, `lean4/Eighth/Reach.lean` (`costA8_eq`, `reach8_iff_r`) as the
shape of the additivity.  The legacy files use Mathlib `Finset` sums and `Classical`
(their axioms include `Classical.choice`); this module is a core-only rebuild on Lean 4.33.0
that reuses the carrier of `WitnessedDifference.PairExcessCost` (the seed-22 state
`St`, its four changes `Step`, `Reach`, `AddReach`, `size`, `Step.size_step`,
`Reach.size_le`, `Reach.additions`, `first_change_adds_term`, `Same`, `phi`) and does not
restate what that module carries.

Layer: operational specification.  It states an exact change count on a finite change system.
It is not a formal distinction between objects, not a structural obstruction, and not a
performed witnessing.

## Contents

* `addReach_size`, `addReach_iff_size`: a sequence of additions raises the size by its length,
  and a sequence of changes is additions only exactly when it raises the size by its length.
  The reverse direction of `addReach_iff_size` is `PairExcessCost.Reach.additions`; the forward
  direction (`addReach_size`) is new.
* `step_parity`, `reach_parity`: every change flips the parity of the size, so the size of the
  start, the size of the end and the length of a sequence always add to an even number.
* `IsMin P m`: `m` is the least `k` with `P k` (the shape of every minimum below).
* `fewest_changes_size`: **the minimum**.  Task: reach the well-formed state `g` itself (the same
  term count and the same list of assertions) from `empty`.  Comparison class: every finite
  sequence `Reach empty g k` of the four changes (add a term, add an assertion between present
  terms, remove an asserted atom, identify two different present terms).  Cost: the number of
  changes `k`.  Minimum: `g.size`, attained by additions only and bounded below for every
  sequence in the class.  This is the new content of the module: its lower bound
  `size_le_length` is `PairExcessCost.Reach.size_le` at the start `empty` (where `empty.size = 0`),
  and its upper bound `addReach_state` assembles `PairExcessCost.addReach_terms` and
  `addReach_atoms` into additions that reach `g` itself.
* `shortest_are_additions`, `shortest_attained_by_additions`: a sequence of the shortest length
  `g.size` is additions only (no removal, no identification); additions attain it.
  `shortest_are_additions` is `PairExcessCost.Reach.additions` specialised to the start `empty`.
* `result_iff`: a state is reachable from `empty` iff it is well formed (the empty state included).
* `reach_exact_iff`: for well-formed `G`, `H` with every atom of `H` satisfying `p` (hypothesis
  `hp`), reaching `H` itself from `G` by `StepOn p` is possible iff `H` has a term or `G` has none.
  The hypothesis `hp` is needed: `reach_exact_needs_hp` is the decided countermodel
  (`p = isOn .r`, `G = empty`, `H` one term with the atom `0 s 0`: the right side holds and `H`
  is not reached).  `reach_decided_by_part` reads this for the single-relation sequences of
  one part: the reachability of `H` from `G` is the reachability of the `q`-part of `H` from
  the `q`-part of `G`, so the other relation imposes nothing.
* `part q G`, `total q G`, `StepOn`, `ReachOn`: the single-relation system.  `part q G` keeps
  the terms and the atoms of relation `q`; `ReachOn (isOn q)` is the sequences whose added
  atoms are of relation `q` (the legacy seventh seed on that part).
* `part_fewest_changes`: the minimum for the single-relation system is the size of the part.
  `part_minimum_same_with_and_without_restriction` states that the same number is also the
  minimum over all of `Reach` (no restriction on the added atoms): the restriction to relation `q`
  does not change the minimum, it only makes the system the single-relation one of the source.
* `cost_adds_up`: **additivity**.  The fewest changes to `g` is the fewest changes to its
  `q`-part plus the number of atoms of the other relation (`size = size (part q) + total q.other`),
  stated for minima of sequences; `cost_not_sum_of_parts`: the two single-relation minima add up
  to the two-relation minimum plus the number of terms (the shared terms are counted twice).
* Negative fixtures: `nonwf_not_a_result` (an atom between absent terms is not reached),
  `one_term_costs_not_sum` (the one-term state: each part costs 1, the state costs 1, and
  `1 + 1 ≠ 1`), `non_shortest_uses_removal` (a sequence of length 3 reaches the one-term state,
  its size is 1, and it is not additions only), `exact_vs_result` (the state `pairState` of
  `PairExcessCost` costs 3 changes to reach itself and 1 change to reach its result: the task
  changes the minimum), `restricted_step_class_is_smaller` (an atom of relation `s` is a change of `Step` and
  not of `StepOn (isOn .r)`: the restricted class is a proper subclass, with the same minimum),
  `reach_exact_needs_hp` (the hypothesis `hp` of `reach_exact_iff` is needed).


## Admissions

* `S0_lean_core_host`: Lean 4.33.0 core only.
* Chosen carrier: `St` of `PairExcessCost` (`n` terms written `0 … n − 1`, assertions as a list of
  atoms).  The list order is data here: states are compared as lists (`DecidableEq`), so the
  minimum is for reaching the state with exactly that list.  `PairExcessCost` compares states up
  to `List.Perm` and up to `Same`; the difference is exactly `exact_vs_result`.
* Chosen reading of identification: the **sum reading**.  `St.identify` maps every atom and
  keeps all of them, so merged multiplicities add and nothing cancels (the legacy
  `NDSt.identify` sum over a fibre).  Under this reading the cost is the size.
* Chosen cost measure: the number of changes of a sequence (`Reach` index).
* Chosen change system: the four changes of `PairExcessCost.Step`, inherited from the source's
  `Step9` (reading C-inh there).
* `DecidableEq` on `Rel` and `Atom` (derived in `PairExcessCost`, used in `part`).

## Restated against the source

* The legacy `Step9.size_step` needs `s.WF` because multiplicities are `Nat`-valued functions and
  removal is guarded by `M q (x, y) ≠ 0`.  On the list carrier the constructor of removal
  already carries membership, so `PairExcessCost.Step.size_step` holds for every state; no
  well-formedness hypothesis is used for parity here.  Well-formedness is used only where the
  bound on the atoms matters (`fewest_changes_size`, `result_iff`, `reach_exact_iff`).
* The legacy `fewest_changes9` states `Reach9 empty9 g g.size ∧ ∀ n, Reach9 empty9 g n → g.size ≤ n`.
  `fewest_changes_size` states the same through `IsMin`; the lower bound is
  `PairExcessCost.Reach.size_le` and is not re-derived.
* The legacy cost-is-size statements are about `Reach9`.  No statement here is `rfl` on a
  recorded cost field: every cost is `IsMin` of a predicate on sequences of changes.
* The legacy `cost_adds_up9` is `rfl` on `NDSt.size`.  Here the corresponding statement is about
  minima of sequences (`cost_adds_up`), with the size identity (`size_split`) only as its
  arithmetic.
* The legacy seventh seed is a separate `Step7` on `NSt`.  Here the seventh seed on one part is the
  restricted change system `StepOn (isOn q)` on `St`, and the two parts are `part .r G`
  and `part .s G`.  The legacy `Reach9.proj` and the embeddings `NSt.ofR`, `Step7.ofR` are not
  carried.

## Left out, open or owed

* The eighth seed with its two given names (`costA8_eq`, `reach8_iff_r`, `givenA4`, `givenB4`): the
  carrier `St` has no named terms, so the eighth's `r`-part-plus-`s`-total law is carried only in
  its ninth (nothing given) form `cost_adds_up`.  The eighth's statement with names is OWED.
* The legacy exchange of relations `swap` and `Reach9.swap` are not carried; `cost_adds_up` is
  stated for both `q` instead, which gives the swapped additivity.
* The legacy `results_pair9` (any two well-formed parts on the same terms make a result) is the
  statement `result_iff` applied to a list that concatenates the two parts; it is not stated
  separately.  The legacy cycle, symmetry, totality and unboundedness results of `Ninth/Reach.lean`
  are not carried.
* `first_change_adds_term` is `PairExcessCost.first_change_adds_term` and is not restated.
-/

namespace WitnessedDifference.TwoRelationChangeCost

open WitnessedDifference.PairExcessCost

/-! ## Additions move the size by exactly one -/

/-- A single addition raises the size by one. -/
theorem addStep_size {G H : St} (h : AddStep G H) : H.size = G.size + 1 := by
  cases h with
  | addTerm => simp [St.size, St.addTerm]; omega
  | add a hx hy => simp [St.size, St.add]; omega

/-- `k` additions raise the size by `k`. -/
theorem addReach_size {G H : St} {k : Nat} (h : AddReach G H k) : H.size = G.size + k := by
  induction h with
  | refl => omega
  | step _ st ih =>
    have := addStep_size st
    omega

/-- A sequence of changes is additions only exactly when it raises the size by its length. -/
theorem addReach_iff_size {G H : St} {k : Nat} (r : Reach G H k) :
    AddReach G H k ↔ H.size = G.size + k :=
  ⟨addReach_size, r.additions⟩

/-! ## Parity -/

/-- Every change flips the parity of the size. -/
theorem step_parity {G H : St} (h : Step G H) : (G.size + H.size) % 2 = 1 := by
  rcases h.size_step with ⟨e, _⟩ | e <;> omega

/-- The sizes of the ends and the length of a sequence of changes add to an even number. -/
theorem reach_parity {G H : St} {k : Nat} (h : Reach G H k) : (G.size + H.size + k) % 2 = 0 := by
  induction h with
  | refl => omega
  | step _ st ih =>
    rcases st.size_step with ⟨e, _⟩ | e <;> omega

/-! ## The minimum: the size -/

/-- `IsMin P m`: `m` satisfies `P` and no smaller number does. -/
def IsMin (P : Nat → Prop) (m : Nat) : Prop := P m ∧ ∀ k, P k → m ≤ k

/-- A predicate has at most one minimum. -/
theorem isMin_unique {P : Nat → Prop} {a b : Nat} (ha : IsMin P a) (hb : IsMin P b) : a = b :=
  Nat.le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

/-- `g.size` additions reach the well-formed state `g` itself from the empty state: first the
terms, then the atoms. -/
theorem addReach_state {g : St} (hw : g.WF) : AddReach empty g g.size := by
  cases g with
  | mk n A =>
    have := AddReach.trans (addReach_terms n) (addReach_atoms n A hw)
    exact this

/-- A sequence from the empty state reaches a state of size at most its length. -/
theorem size_le_length {g : St} {k : Nat} (r : Reach empty g k) : g.size ≤ k := by
  have := r.size_le
  have h0 : empty.size = 0 := rfl
  omega

/-- **Fewest changes = size.**  Task: reach the well-formed state `g` itself from `empty`.
Comparison class: every finite sequence `Reach empty g k` of the four changes.  Cost: the number
of changes `k`.  The minimum is `g.size`. -/
theorem fewest_changes_size {g : St} (hw : g.WF) : IsMin (Reach empty g) g.size :=
  ⟨(addReach_state hw).reach, fun _ r => size_le_length r⟩

/-- Additions attain the minimum. -/
theorem shortest_attained_by_additions {g : St} (hw : g.WF) :
    AddReach empty g g.size ∧ IsMin (Reach empty g) g.size :=
  ⟨addReach_state hw, fewest_changes_size hw⟩

/-- **Every shortest sequence is additions only.**  A sequence from the empty state whose length is
the size of its end uses no removal and no identification. -/
theorem shortest_are_additions {g : St} {k : Nat} (r : Reach empty g k) (hk : k = g.size) :
    AddReach empty g k := by
  apply r.additions
  have h0 : empty.size = 0 := rfl
  omega

/-- The states reachable from the empty state are exactly the well-formed ones. -/
theorem result_iff (g : St) : (∃ k, Reach empty g k) ↔ g.WF :=
  ⟨fun ⟨_, r⟩ => r.wf empty_wf, fun hw => ⟨g.size, (addReach_state hw).reach⟩⟩

/-! ## The single-relation system -/

/-- The atom is of relation `q`. -/
def isOn (q : Rel) (a : Atom) : Prop := a.q = q

/-- One change in which every added atom satisfies `p`; `p := isOn q` is the single-relation
system of the seventh seed, `p := fun _ => True` is all of `Step`. -/
inductive StepOn (p : Atom → Prop) : St → St → Prop
  | addTerm (G : St) : StepOn p G G.addTerm
  | add (G : St) (a : Atom) (hp : p a) (hx : a.x < G.n) (hy : a.y < G.n) : StepOn p G (G.add a)
  | remove (G : St) (a : Atom) (h : a ∈ G.A) : StepOn p G (G.remove a)
  | identify (G : St) (u v : Nat) (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v) :
      StepOn p G (G.identify u v)

/-- `ReachOn p G H k`: `H` is reached from `G` by `k` changes of `StepOn p`. -/
inductive ReachOn (p : Atom → Prop) : St → St → Nat → Prop
  | refl (G : St) : ReachOn p G G 0
  | step {G H K : St} {k : Nat} : ReachOn p G H k → StepOn p H K → ReachOn p G K (k + 1)

theorem StepOn.step {p : Atom → Prop} {G H : St} (h : StepOn p G H) : Step G H := by
  cases h with
  | addTerm => exact Step.addTerm G
  | add a _ hx hy => exact Step.add G a hx hy
  | remove a h => exact Step.remove G a h
  | identify u v hu hv huv => exact Step.identify G u v hu hv huv

theorem ReachOn.reach {p : Atom → Prop} {G H : St} {k : Nat} (h : ReachOn p G H k) :
    Reach G H k := by
  induction h with
  | refl => exact Reach.refl _
  | step _ st ih => exact Reach.step ih st.step

theorem ReachOn.trans {p : Atom → Prop} {G H K : St} {j k : Nat} (h1 : ReachOn p G H j)
    (h2 : ReachOn p H K k) : ReachOn p G K (j + k) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact ReachOn.step ih st

theorem ReachOn.single {p : Atom → Prop} {G H : St} (h : StepOn p G H) : ReachOn p G H 1 :=
  ReachOn.step (ReachOn.refl G) h

/-- The terms of `St` that carry atoms of relation `q` only, and only those atoms. -/
def part (q : Rel) (G : St) : St := ⟨G.n, G.A.filter (fun a => decide (a.q = q))⟩

/-- The number of atoms of relation `q`. -/
def total (q : Rel) (G : St) : Nat := (G.A.filter (fun a => decide (a.q = q))).length

theorem part_wf {q : Rel} {G : St} (hw : G.WF) : (part q G).WF := by
  intro a ha
  exact hw a (List.mem_filter.1 ha).1

theorem part_isOn {q : Rel} {G : St} {a : Atom} (ha : a ∈ (part q G).A) : isOn q a := by
  have := (List.mem_filter.1 ha).2
  simpa [isOn] using this

theorem total_rs (A : List Atom) :
    (A.filter (fun a => decide (a.q = Rel.r))).length +
      (A.filter (fun a => decide (a.q = Rel.s))).length = A.length := by
  induction A with
  | nil => rfl
  | cons a t ih =>
    cases hq : a.q <;> simp [hq] <;> omega

/-- The size splits as the size of the `q`-part plus the atoms of the other relation. -/
theorem size_split (q : Rel) (G : St) : G.size = (part q G).size + total q.other G := by
  have := total_rs G.A
  show G.n + G.A.length = (G.n + total q G) + total q.other G
  cases q
  · show _ = _ + (G.A.filter (fun a => decide (a.q = Rel.s))).length
    unfold total
    omega
  · show _ = _ + (G.A.filter (fun a => decide (a.q = Rel.r))).length
    unfold total
    omega

/-- The size of the `r`-part plus the size of the `s`-part is the size plus the terms. -/
theorem size_parts (G : St) : (part .r G).size + (part .s G).size = G.size + G.n := by
  have := total_rs G.A
  show (G.n + total .r G) + (G.n + total .s G) = (G.n + G.A.length) + G.n
  unfold total
  omega

/-- The terms are added by the single-relation system as well. -/
theorem reachOn_terms (p : Atom → Prop) (n : Nat) : ReachOn p empty ⟨n, []⟩ n := by
  induction n with
  | zero => exact ReachOn.refl _
  | succ m ih => exact ReachOn.step ih (StepOn.addTerm ⟨m, []⟩)

/-- The atoms satisfying `p` are added one at a time. -/
theorem reachOn_atoms (p : Atom → Prop) (n : Nat) :
    ∀ L : List Atom, (∀ a ∈ L, p a ∧ a.x < n ∧ a.y < n) → ReachOn p ⟨n, []⟩ ⟨n, L⟩ L.length
  | [], _ => ReachOn.refl _
  | a :: L, h => by
    have r := reachOn_atoms p n L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    exact ReachOn.step r (StepOn.add ⟨n, L⟩ a ha.1 ha.2.1 ha.2.2)

/-- **Fewest changes in the single-relation system = size of the part.**  Task: reach the
`q`-part of the well-formed state `g` from `empty`.  Comparison class: finite sequences of
`StepOn (isOn q)` (the four changes with added atoms of relation `q` only).  Cost: the number of
changes. -/
theorem part_fewest_changes {g : St} (q : Rel) (hw : g.WF) :
    IsMin (ReachOn (isOn q) empty (part q g)) (part q g).size := by
  have hpw := part_wf (q := q) hw
  refine ⟨?_, fun k r => size_le_length r.reach⟩
  have h1 := reachOn_terms (isOn q) g.n
  have h2 := reachOn_atoms (isOn q) g.n (part q g).A
    (fun a ha => ⟨part_isOn ha, (hpw a ha).1, (hpw a ha).2⟩)
  have := h1.trans h2
  exact this

/-- The minimum for the part is the same number over all of `Reach` (added atoms of either
relation allowed) and over the restricted class `ReachOn (isOn q)`: the restriction does not
change the minimum. -/
theorem part_minimum_same_with_and_without_restriction {g : St} (q : Rel) (hw : g.WF) :
    IsMin (ReachOn (isOn q) empty (part q g)) (part q g).size ∧
      IsMin (Reach empty (part q g)) (part q g).size :=
  ⟨part_fewest_changes q hw, fewest_changes_size (part_wf hw)⟩

/-- **Additivity.**  The fewest changes to a well-formed `g` is the fewest changes to its `q`-part
(single-relation system) plus the number of atoms of the other relation. -/
theorem cost_adds_up {g : St} (q : Rel) (hw : g.WF) :
    ∃ a c, IsMin (ReachOn (isOn q) empty (part q g)) a ∧ IsMin (Reach empty g) c ∧
      c = a + total q.other g :=
  ⟨_, _, part_fewest_changes q hw, fewest_changes_size hw, size_split q g⟩

/-- **The costs of the parts do not add up to the cost**: the two single-relation minima add up
to the two-relation minimum plus the number of terms, which both parts count. -/
theorem cost_not_sum_of_parts {g : St} (hw : g.WF) :
    ∃ a b c, IsMin (ReachOn (isOn .r) empty (part .r g)) a ∧
      IsMin (ReachOn (isOn .s) empty (part .s g)) b ∧ IsMin (Reach empty g) c ∧
      a + b = c + g.n :=
  ⟨_, _, _, part_fewest_changes .r hw, part_fewest_changes .s hw, fewest_changes_size hw,
    size_parts g⟩

/-! ## Reaching a state from a state -/

/-- Removing the atoms one at a time leaves the terms. -/
theorem reachOn_clear (p : Atom → Prop) (n : Nat) :
    ∀ A : List Atom, ReachOn p ⟨n, A⟩ ⟨n, []⟩ A.length
  | [] => ReachOn.refl _
  | a :: t => by
    have h1 : ReachOn p ⟨n, a :: t⟩ ⟨n, t⟩ 1 := by
      have st := StepOn.remove (p := p) ⟨n, a :: t⟩ a List.mem_cons_self
      simp only [St.remove, del_cons_self] at st
      exact ReachOn.single st
    have := ReachOn.trans h1 (reachOn_clear p n t)
    simpa [Nat.add_comm] using this

/-- Identifying the last two terms, `m` times, leaves one term. -/
theorem reachOn_collapse (p : Atom → Prop) : ∀ m : Nat, ReachOn p ⟨m + 1, []⟩ ⟨1, []⟩ m
  | 0 => ReachOn.refl _
  | m + 1 => by
    have st := StepOn.identify (p := p) ⟨m + 2, []⟩ 0 (m + 1) (by show 0 < m + 2; omega)
      (by show m + 1 < m + 2; omega) (by omega)
    have e : (⟨m + 2, []⟩ : St).identify 0 (m + 1) = ⟨m + 1, []⟩ := rfl
    rw [e] at st
    have := ReachOn.trans (ReachOn.single st) (reachOn_collapse p m)
    rw [Nat.add_comm 1 m] at this
    exact this

/-- Adding `m` terms to an assertion-free state. -/
theorem reachOn_grow (p : Atom → Prop) (n : Nat) :
    ∀ m : Nat, ReachOn p ⟨n, []⟩ ⟨n + m, []⟩ m
  | 0 => ReachOn.refl _
  | m + 1 => ReachOn.step (reachOn_grow p n m) (StepOn.addTerm ⟨n + m, []⟩)

/-- **The terms decide reachability.**  For well-formed `G` and `H` whose atoms all satisfy `p`,
`H` itself is reached from `G` by changes of `StepOn p` iff `H` has a term or `G` has none.  The
condition on the atoms of `H` (`hp`) is needed: see `reach_exact_needs_hp`. -/
theorem reach_exact_iff (p : Atom → Prop) {G H : St} (hG : G.WF) (hH : H.WF)
    (hp : ∀ a ∈ H.A, p a) : (∃ k, ReachOn p G H k) ↔ 0 < H.n ∨ G.n = 0 := by
  constructor
  · rintro ⟨k, r⟩
    by_cases h0 : G.n = 0
    · exact Or.inr h0
    · exact Or.inl (r.reach.n_pos hG (by omega))
  · intro h
    cases H with
    | mk m B =>
      have hB : ∀ a ∈ B, p a ∧ a.x < m ∧ a.y < m := fun a ha => ⟨hp a ha, hH a ha⟩
      by_cases h0 : G.n = 0
      · rw [eq_empty_of_wf hG h0]
        exact ⟨_, (reachOn_terms p m).trans (reachOn_atoms p m B hB)⟩
      · have hn : 0 < m := by
          rcases h with h | h
          · exact h
          · exact absurd h h0
        obtain ⟨j, hj⟩ : ∃ j, G.n = j + 1 := ⟨G.n - 1, by omega⟩
        have r1 : ReachOn p G ⟨G.n, []⟩ G.A.length := by
          cases G with
          | mk n A => exact reachOn_clear p n A
        rw [hj] at r1
        have r2 := r1.trans (reachOn_collapse p j)
        have r3 := r2.trans (reachOn_grow p 1 (m - 1))
        have e : 1 + (m - 1) = m := by omega
        rw [e] at r3
        exact ⟨_, r3.trans (reachOn_atoms p m B hB)⟩

/-- **Reachability is decided by one part.**  For well-formed `G` and `H`, `H` is reached from `G`
by the four changes iff the `q`-part of `H` is reached from the `q`-part of `G` by the
single-relation changes; the atoms of the other relation impose nothing. -/
theorem reach_decided_by_part (q : Rel) {G H : St} (hG : G.WF) (hH : H.WF) :
    (∃ k, Reach G H k) ↔ ∃ k, ReachOn (isOn q) (part q G) (part q H) k := by
  constructor
  · rintro ⟨k, r⟩
    have c : 0 < H.n ∨ G.n = 0 := by
      by_cases h0 : G.n = 0
      · exact Or.inr h0
      · exact Or.inl (r.n_pos hG (by omega))
    exact (reach_exact_iff (isOn q) (part_wf hG) (part_wf hH) (fun _ ha => part_isOn ha)).2 c
  · intro h
    have c := (reach_exact_iff (isOn q) (part_wf hG) (part_wf hH) (fun _ ha => part_isOn ha)).1 h
    obtain ⟨k, r⟩ := (reach_exact_iff (fun _ => True) hG hH (fun _ _ => trivial)).2 c
    exact ⟨k, r.reach⟩

/-! ## Negative fixtures -/

/-- An atom between terms that are not there: the state with no term and the atom `0 r 0`. -/
def badState : St := ⟨0, [⟨.r, 0, 0⟩]⟩

/-- A state that is not well formed is not reached from the empty state, so "result iff well
formed" cannot drop the well-formedness. -/
theorem nonwf_not_a_result : ¬ badState.WF ∧ ¬ ∃ k, Reach empty badState k := by
  have hn : ¬ badState.WF := by
    intro h
    have := (h ⟨.r, 0, 0⟩ (by simp [badState])).1
    exact absurd this (by decide)
  exact ⟨hn, fun h => hn ((result_iff badState).1 h)⟩

/-- The one-term state: every part costs one change, the state costs one change, and the costs of
the parts do not add up to it. -/
theorem one_term_costs_not_sum :
    IsMin (ReachOn (isOn .r) empty (part .r oneTerm)) 1 ∧
      IsMin (ReachOn (isOn .s) empty (part .s oneTerm)) 1 ∧
      IsMin (Reach empty oneTerm) 1 ∧
      ∀ a b c, IsMin (ReachOn (isOn .r) empty (part .r oneTerm)) a →
        IsMin (ReachOn (isOn .s) empty (part .s oneTerm)) b →
        IsMin (Reach empty oneTerm) c → a + b ≠ c := by
  have hw : oneTerm.WF := fun _ h => absurd h List.not_mem_nil
  have h1 := part_fewest_changes .r hw
  have h2 := part_fewest_changes .s hw
  have h3 := fewest_changes_size hw
  have e : (part .r oneTerm).size = 1 := by decide
  have e' : (part .s oneTerm).size = 1 := by decide
  have e'' : oneTerm.size = 1 := by decide
  rw [e] at h1
  rw [e'] at h2
  rw [e''] at h3
  refine ⟨h1, h2, h3, ?_⟩
  intro a b c ha hb hc
  have := isMin_unique ha h1
  have := isMin_unique hb h2
  have := isMin_unique hc h3
  omega

/-- A sequence of length 3 reaches the one-term state (add a term, add an atom, remove it), its
size is 1, so it is longer than the minimum and is not additions only: shortness in
`shortest_are_additions` is a real hypothesis. -/
theorem non_shortest_uses_removal :
    ∃ k, Reach empty oneTerm k ∧ k ≠ oneTerm.size ∧ ¬ AddReach empty oneTerm k := by
  have s1 := Step.addTerm empty
  have s2 := Step.add empty.addTerm ⟨.r, 0, 0⟩ (by decide) (by decide)
  have s3 := Step.remove (empty.addTerm.add ⟨.r, 0, 0⟩) ⟨.r, 0, 0⟩ (by simp [St.add, St.addTerm, empty])
  have e : (empty.addTerm.add ⟨.r, 0, 0⟩).remove ⟨.r, 0, 0⟩ = oneTerm := by decide
  rw [e] at s3
  have r : Reach empty oneTerm 3 := Reach.step (Reach.step (Reach.single s1) s2) s3
  refine ⟨3, r, by decide, fun h => ?_⟩
  have := addReach_size h
  revert this
  decide

/-- The task changes the minimum: the state `pairState` of `PairExcessCost` (the one-term state with
`0 r 0` and `0 s 0` added) takes 3 changes to reach itself and 1 change to reach a state of its
result. -/
theorem exact_vs_result :
    IsMin (Reach empty pairState) 3 ∧
      (∃ H, Same H pairState ∧ Reach empty H 1) ∧
      ∀ H k, Same H pairState → Reach empty H k → 1 ≤ k := by
  have hw : pairState.WF := by
    intro a ha
    simp [pairState, oneTerm, St.add] at ha
    rcases ha with e | e <;> subst e <;> decide
  have h := fewest_changes_size hw
  have hs : pairState.size = 3 := by decide
  rw [hs] at h
  have hf := (fewest_changes hw).1
  have hphi : phi pairState = 1 := fixture_phi_lt_size.2
  rw [hphi] at hf
  refine ⟨h, hf, ?_⟩
  intro H k hH r
  have := (fewest_changes hw).2 H k hH r
  rw [hphi] at this
  exact this

/-- The restricted step class is strictly smaller: an atom of relation `s` added to the one-term
state is a change of `Step` and is not a change of `StepOn (isOn .r)`.  (It does not change the
minimum: see `part_minimum_same_with_and_without_restriction`.) -/
theorem restricted_step_class_is_smaller :
    Step oneTerm (oneTerm.add ⟨.s, 0, 0⟩) ∧
      ¬ StepOn (isOn .r) oneTerm (oneTerm.add ⟨.s, 0, 0⟩) := by
  refine ⟨Step.add oneTerm ⟨.s, 0, 0⟩ (by decide) (by decide), ?_⟩
  intro h
  cases h with
  | add a hp hx hy => simp [isOn] at hp

/-- Sequences of `StepOn (isOn q)` from a state with atoms of relation `q` only keep that. -/
theorem reachOn_isOn_atoms {q : Rel} {G H : St} {k : Nat} (h : ReachOn (isOn q) G H k)
    (hG : ∀ a ∈ G.A, isOn q a) : ∀ a ∈ H.A, isOn q a := by
  induction h with
  | refl => exact hG
  | step _ st ih =>
    cases st with
    | addTerm => exact ih
    | add a hp _ _ =>
      intro b hb
      rcases List.mem_cons.1 hb with e | hb'
      · subst e
        exact hp
      · exact ih b hb'
    | remove a _ => exact fun b hb => ih b (mem_of_mem_del hb)
    | identify u v _ _ _ =>
      intro b hb
      obtain ⟨c, hc, e⟩ := List.mem_map.1 hb
      subst e
      exact ih c hc

/-- The hypothesis `hp` of `reach_exact_iff` is needed: with `p = isOn .r`, from `empty` the state
with one term and the atom `0 s 0` is well formed and has a term, but is not reached. -/
theorem reach_exact_needs_hp :
    ∃ H : St, H.WF ∧ (0 < H.n ∨ empty.n = 0) ∧ ¬ ∃ k, ReachOn (isOn .r) empty H k := by
  refine ⟨⟨1, [⟨.s, 0, 0⟩]⟩, ?_, Or.inl (by decide), ?_⟩
  · intro a ha
    simp at ha
    subst ha
    decide
  · rintro ⟨k, r⟩
    have := reachOn_isOn_atoms r (fun _ h => absurd h List.not_mem_nil) ⟨.s, 0, 0⟩
      (by simp)
    simp [isOn] at this

end WitnessedDifference.TwoRelationChangeCost
