import Aleph.«1.1.0.0.134.PairExcessCost»
import Aleph.«1.1.0.0.116.MarkedGaugeTransport»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/GaugeCostDistance.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Seed-23 change cost: `n` plus the least shift sum; seed-22 exchange and rewriting

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, the core-only
packages `lean4_core/Twentythird/` and `lean4_core/Twentysecond/` (toolchain 4.33.1 there,
rebuilt here on Lean 4.33.0 core):

* `Twentythird/Raise.lean`: `raiseAtoms`, `raise`, `raiseN`, `raiseTo`, `excess_raise`,
  `excess_raiseTo_all`, `raise_wf`, `raise_size`, `excess_out`;
* `Twentythird/Same.lean`: `Gen3`, `Same3`, `gen3_iff_same3`;
* `Twentythird/Nothing.lean`: `Same3.loop`, `Same3.twoWay`, `Same3.around`;
* `Twentythird/Cost.lean`: `Cost3`, `cost3_iff`, `shiftSum`, `cost3_iff_min`, `cost3_two`,
  `phi_ge_around`, `cost3_three_ge`, `loops_and_two_way_do_not_fix_the_cost`,
  `Step.not_same3`, `Step.cost3_odd`, `Step.cost3_le`, `adding_a_term_raises_the_cost`;
* `Twentythird/Fewest.lean`: `Fewest`, `Fewest.plain`, `fewest_iff`, `fewest_two_iff`,
  `four_single_terms_do_not_find_the_fewest`;
* `Twentythird/Rename.lean`: `excess_rename`, `Same3.rename`, `SameW3`, `Gen3.wf_iff`,
  `genW3_iff_sameW3`, `Cost3W`, `cost3_every_writing`, `two_additions_undo3`;
* `Twentysecond/Same.lean`: `Gen`, `gen_iff_same`; `Twentysecond/Swap.lean`: `St.swap`,
  `plain_swap`, `excess_swap`, `phi_swap`, `same_swap_iff`, `swap_wf`, `Step.swap`;
  `Twentysecond/Rename.lean`: `IsRw`, `St.rename`, `plain_rename`, `phi_rename`,
  `Same.rename`, `SameW`, `Gen.wf_iff`, `fewest_changes_every_writing`.

## Provenance

The module is rebuilt on `WitnessedDifference.PairExcessCost`, whose `St`, `Step`, `Reach`,
`plain`, `excess`, `phi`, `gridSum` and `fewest_changes` are imported and used, not repeated.
No source file is copied whole. What follows the source and what does not:

* Definitions, close to the source in wording as well as content: `Gen`, `Gen3`, `GenW3`,
  `IsRw`, `raiseAtoms`, `raise`, `raiseN`, `raiseTo`, `lowBound`, `lift`, `Same3`, `SameW3`,
  `Cost3`, `Cost3W`, `shiftSum`, `Fewest`, `swap`, `rename`, `SameW`, `fourWitness`,
  `raiseAllBut`, `triTwelve`, `triSix`.
* Statements, close to the source: the theorems that carry a source name in the list above
  or in "Restated against the source", and the source's stepping stones kept under their names
  (among them `Cost3.unique`, `Cost3.congr`, `phi_of_same3`, `state_of_shift`, `lowBound_le`,
  `mem_raiseAtoms`, `raiseN_wf`, `raiseTo_wf`, `excess_raiseN`, `excess_raiseTo`,
  `Same3.symm`, `Same3.trans`, `gen_strip`, `gen_plain`, `Gen3.size_parity`, `Cost3.parity`,
  `SameW3.symm`, `SameW3.trans`, `GenW3.wf_iff`).
* Derivations that still follow the source closely: the counts of raised atoms
  (`count_raiseAtoms_r`, `count_raiseAtoms_s`, `excess_raise`, `excess_raiseTo_all`), each a
  short case split or a single rewrite.
* Derivations written for this module, on a decomposition of its own:
  the three generated relations go through one closure principle each (`Gen.closure_le`,
  `Gen3.closure_le`, `GenW3.closure_le`) in place of repeated inductions;
  `Same3.refl`, `Same3.symm`, `Same3.trans` are read off the bridge `same3_iff_sameFixed`
  (equality of root-0 normal forms);
  the cost section rests on `phi_le_of_reach_empty`, `reached_at_phi`, `Cost3.le_phi`,
  `phi_eq_shift` and `shiftSum_of_diff`, and `cost3_iff_min` is put together from
  `changes_ge_shift` and `shift_attained`, not from `cost3_iff`;
  the two-term form goes through `shiftSum_two` and `shiftSum_two_least`, the three-term
  bound through `reach_three_ge` and `cost3_three_of_meets`;
  parity goes through `reach_size_parity` and `reach_parity_same3`;
  the fewest section through `phi_eq_size_of_plain`, `Fewest.size_le_phi`,
  `natAbs_add_eq_iff`, and the set criterion `fewest_iff_no_set_lowers`, from which the
  four-term fixture is read with the set `{0, 3}`;
  the rewriting section through `excess_rename_inv`, `same3_rename_back`,
  `GenW3.wf_and_sameW3` and `reach_fixed_writing`;
  the exchange and rewriting of seed 22 through one generic `plain_map_inj`, `count_map_injOn`
  and `map_del_injOn`.
  New against the source: the exchange inequality and the minimiser chain (`masks`,
  `shiftSum_exchange`, `local_min_global`, `shiftSum_minimiser_exists`, `cost3_exists`), the
  bridges, `pairK` by raising, `phi_cost_step_le`, the fixtures.
* Measured copy share (line-set comparison: code lines after the namespace line, comments and
  docstrings left out, trimmed, against the trimmed lines of the nine source files named
  above): 1248 code lines, 230 of them (18.4 percent) equal to a source line. Of the 230,
  43 are lines of definitions (of 66), 48 lines of theorem statements (of 364), and
  139 lines of derivations (of 816); 56 of the 139 are longer than twelve characters, the
  others are of the kind `omega`, `constructor`, `· intro h`.

Layer: operational specification. The module prices reaching a result under the four declared
kinds of change and states which states of a result are cheapest. Its lower bounds range over
the declared class of change sequences only. It is not a formal distinction on its own, not a
structural obstruction outside that class, not a performed witnessing, and it carries no
physical reading.

## Contents

* Seed 22, generated sameness: `Gen` and `gen_iff_same` (on well-formed states the sameness
  generated by rearranging and by one `x r y` with one `x s y` is `PairExcessCost.Same`).
* Seed 22, exchange of `r` and `s`: `swap`, `excess_swap`, `phi_swap`, `same_swap_iff`,
  `swap_wf`, `step_swap`, `reach_swap`.
* Seed 22, rewriting of the terms: `IsRw`, `rename`, `plain_rename`, `phi_rename`,
  `excess_rename`, `same_rename`, `SameW`, `fewest_changes_every_writing`.
* Raising a term on atom lists: `raise`, `excess_raise` (the excess at two present terms `u, v`
  moves by `[u = x] − [v = x]`), `excess_raiseTo_all`, `raise_size`.
* Seed 23 sameness: `Gen3`, `Same3`, `gen3_iff_same3` (well-formed states), what it keeps
  (`Same3.loop`, `Same3.twoWay`, `Same3.around`), and its extension by rewriting (`SameW3`,
  `GenW3`, `genW3_iff_sameW3`).
* The cost: `Cost3`, `cost3_iff`, `shiftSum`, `changes_ge_shift`, `shift_attained`,
  `cost3_iff_min`, `cost3_of_minimiser`, `cost3_exists`, `cost3_every_writing`, `cost3_swap`.
* Closed forms: `cost3_two`, `phi_ge_around`, `reach_three_ge`, `cost3_three_ge`,
  `loops_and_two_way_do_not_fix_the_cost`.
* Parity and rise: `step_not_same3`, `Cost3.parity`, `step_cost3_odd`, `step_cost3_le`,
  `phi_cost_step_le`, `fewest_step_cost_le`, `adding_a_term_raises_the_cost`.
* States asserting the fewest: `Fewest`, `Fewest.plain`, `fewest_iff`, `fewest_two_iff`,
  `fewest_iff_no_set_lowers`, `four_single_terms_do_not_find_the_fewest`.
* `two_additions_undo3`, `two_additions_not_undone22`.
* Helper lemmas (the closure principles, unfoldings such as `raiseAtoms_same`, counts,
  `gridSum` arithmetic, well-formedness transport, `natAbs_add_eq_iff`) are stepping stones and
  are not offered as results.

## The minima and lower bounds: task, comparison class, cost

* `Cost3 G c`, `cost3_iff_min`, `cost3_of_minimiser`, `cost3_exists`, `cost3_two`, and the
  lower bounds `changes_ge_shift`, `reach_three_ge`, `cost3_three_ge`, `Cost3.le_phi`.
  Task: starting from `PairExcessCost.empty`, reach some state `H` of the result of `G`
  (`Same3 H G`: equally many terms, excess tables differing by `g x − g y` on the present terms).
  Comparison class: every finite sequence of `PairExcessCost.Step` changes
  (`Reach empty H k`), each change one of: add a term, add an assertion between present terms,
  remove an asserted atom, identify two different present terms.
  Cost: the number of changes `k`.
  Value: `n + min_g Σ_{x,y<n} |e(x, y) + g x − g y|` with `g` ranging over all `Nat → Int`
  (`cost3_iff_min`); the least value is attained by some `g` and so every well-formed state
  has a cost (`cost3_exists`); the lower bound holds for every sequence (`changes_ge_shift`)
  and every `g` is attained by additions only (`shift_attained`).
* `phi_le_of_reach_empty`, `reach_parity_same3`: the same class and cost with the end state
  fixed (`phi H ≤ k`), and the parity of `k` for an end state in the result of `G`.
* `Cost3W`, `cost3_every_writing`, `reach_fixed_writing`: the same task with the result taken
  up to rewriting of the terms as well (`SameW3 H G`); same class, same cost, same value.
* `fewest_changes_every_writing`: seed 22; task: reach a state `H` with `SameW H G`; class and
  cost as above; value `phi G`.
* `shiftSum_minimiser_exists`, `local_min_global`, `shiftSum_two_least`: task: make
  `shiftSum G g` least; comparison class: all `g : Nat → Int`; cost: `shiftSum G g`, unit
  weight on every ordered pair of present terms, loops included.
* `Fewest G`, `fewest_iff`, `fewest_two_iff`, `fewest_iff_no_set_lowers`, `Fewest.size_le_phi`:
  task: be a well-formed state of the result of `G`; comparison class: all well-formed `H`
  with `Same3 H G`; cost: the number of atoms `H.A.length`.
* `phi_ge_around`: a lower bound on `phi H` (the seed-22 cost of the state `H` itself, task
  class and cost as in `PairExcessCost.fewest_changes`) for well-formed three-term states.
* `step_cost3_le`, `phi_cost_step_le`, `fewest_step_cost_le`: upper bounds on the cost after
  one change, same task, class and cost as `Cost3`.

## Carrier caveat: no statement about `Phi_1` (translation OWED)

`shiftSum G g` sums `|e(x, y) + g x − g y|` with unit weight over all `n²` ordered pairs of
present terms: both orders of every pair and the loops `(x, x)`, for an integer table `e` that
need not be antisymmetric and whose loops need not vanish. The DAG node TFQ-0003
(`ProjectionObstruction.DualWitness.ZeroGap`) is about an L1 minimum over potentials on edge
cochains of a declared finite complex. Nothing here identifies the two, and no equality with
`Phi_1` is stated. A translation would have to present the `n²` ordered pairs, loops included,
as rows of a linear system with `K = e` and `(M γ)(x, y) = γ y − γ x`, or restrict to
antisymmetric loop-free tables where the ordered-pair sum is twice a sum over unordered pairs,
and match weights and orientations. That translation is OWED. Loops and two-way sums are a
part of the table that no `g` moves (`Same3.loop`, `Same3.twoWay`); edge cochains have no
counterpart for it.

## Admissions

* `S0_lean_core_host`: Lean 4.33 core as host logic; axioms `propext` and `Quot.sound` only.
* `S5_additive_cost_target`: the chosen cost measure is the number of changes, additive along
  a sequence (`Reach`); used by every `Cost3`, `Cost3W` statement.
* `M1_carrier_multiplicity`: assertions are counted with multiplicity; chosen carrier
  `PairExcessCost.St` (`n : Nat` terms written `0 … n − 1`, atoms as a `List Atom`, the order of
  the list not data, no quotient type formed).
* `M3_step_history_dynamics`: results are compared through sequences of `Step` changes.
* Readings inherited through `PairExcessCost`: `C-inh` (the ninth seed's states and changes),
  the `List.Perm` quotient, and `C-J1` (one `x r y` and one `x s y` on one pair asserted
  together, `x = y` allowed), which fixes the constructor `Gen.pair`.
* Reading `C-H1` of the source (any present term may be raised any number of times) fixes the
  constructor `Gen3.raise`; the given raising sentence (raising `x` adds `x r y` and `y s x`
  once for every other term `y`) fixes `raiseAtoms`.
* Chosen readout: the integer table `excess G x y` and the unit-weight sum `shiftSum` over
  ordered pairs with loops.
* `Cost3` is the least change count over all states of the result, a definition; `Fewest`
  counts atoms.
* A rewriting is a pair `f, g` with `IsRw n f g` (inverse on `0 … n − 1` supplied, not found).
* Well-formedness `St.WF` is a standing hypothesis of the cost statements. `Same3` and
  `shiftSum` read only the present terms, so it could be traded for a cut to the present
  terms; that is not done, and no statement here says the hypothesis is necessary except
  where a fixture is named (`wf_needed`).

## Restated against the source

* `step_cost3_le`: the source `Step.cost3_le` carries the hypothesis `Cost3 G (phi G)`, which
  its derivation does not use; the conclusion `c' ≤ phi G + 1` holds for every well-formed
  `G`. Here that hypothesis is dropped.
* `phi_cost_step_le`, `fewest_step_cost_le`: the reading "from a state whose `phi` is the cost
  of its result, one change raises the cost by at most one" is `phi_cost_step_le`, with the
  hypotheses `G.WF` and `Cost3 G (phi G)`, both used. `fewest_step_cost_le` is its corollary
  for a state asserting the fewest: `Fewest G` enters only through `G.WF` and, by
  `fewest_iff`, `Cost3 G (phi G)`; the part of `Fewest G` saying that no pair is asserted in
  both relations is not used. `phi_cost_without_fewest` is a state under the hypotheses of the
  first that does not assert the fewest.
* `cost3_three_ge`: the source carries an unused `G.WF`; dropped. `reach_three_ge` is the same
  bound for a single sequence of changes.
* `cost3_every_writing`: the source has `Cost3 G c → Cost3W G c`; here both directions.
* `adding_a_term_raises_the_cost`: `pairK k` is term `0` raised `k` times on two terms (a
  rearrangement of the source's list), and the change `Step (pairK k) (pairK k).addTerm` is
  part of the statement.
* `two_additions_undo3`: the two changes are part of the statement (`Reach … 2`);
  `two_additions_not_undone22` adds that seed 22 does not return.
* `four_single_terms_do_not_find_the_fewest`: `together fourWitness.A = []` added.
* Names: `Step.not_same3`, `Step.cost3_odd`, `Step.cost3_le`, `Step.swap`, `Same.rename`,
  `Same3.rename`, `St.swap`, `St.rename` become `step_not_same3`, `step_cost3_odd`,
  `step_cost3_le`, `step_swap`, `same_rename`, `same3_rename`, `swap`, `rename`.
* The source's `same3_nothing_iff` is not re-derived: `same3_nothing_iff_obstructionFree`
  reads it off `RootGaugeNormalization.finite_obstruction_certificate_complete`.

## Carried here and not in the source's Lean

* `shiftSum_minimiser_exists`, `cost3_exists`: the least shift sum is attained, so every
  well-formed state has a cost. The source defines `Cost3` as a predicate and gives its value
  for named states only.
* `local_min_global`, `fewest_iff_no_set_lowers`: a state asserting no pair in both relations
  asserts the fewest exactly when raising no set of its terms once lowers `phi`. The source
  has this in its paper as D7 (the docstring of the source's `Fewest.lean` says D5) with no
  Lean name. Both rest on the exchange inequality `shiftSum_exchange`.
* `cost3_swap`, `same3_swap`, `changes_ge_shift`, `shift_attained`, `phi_cost_step_le`, the
  closure principles `Gen.closure_le`, `Gen3.closure_le`, `GenW3.closure_le`, the fixtures.

## Bridges to Omega

* `same3_iff_sameFixed`: `Same3 G H` is equal term count plus
  `MarkedGaugeTransport.SameFixed` (equal root-0 normal forms on the present terms).
* `same3_nothing_iff_obstructionFree`: the result asserting nothing is
  `RootGaugeNormalization.ObstructionFree` of the excess table.
* `WdpBatch4.Same23` on whole excess functions is not `Same3` (`same23_needs_window`), so
  `WdpBatch4.same23_preserves_loops` and its companions are restated on the present terms.
* Raising: `RootGaugeNormalization.raising_changes_excess_by_gradient` and
  `MarkedGaugeTransport.one_raise_excess` state the shift on integer tables; `excess_raise`
  is the same shift on atom lists, which the cost statements need.

## Left out, OPEN, OWED

* OWED: the carrier translation to TFQ-0003 above.
* Not claimed: that single-term raisings find the fewest with at most three terms (source
  paper and computation only); a three-term closed form (only the lower bound
  `cost3_three_ge`, met by `triTwelve` and `triSix`); that identification respects the
  sameness with at most three terms (source paper only).
* Not carried: the source's `SameW` equivalence and `genW_iff_sameW`, its ninth and seventh
  seed comparisons, `Merge`, `Undo`, `Record`, `readBack`, `merge_loses3`,
  `addTerm_not_respected` (Omega has `MarkedGaugeTransport.added_term_triangle_obstruction`).

## Negative fixtures

* `wf_needed`: without well-formedness `gen3_iff_same3` and `step_not_same3` fail
  (`strayLoop`).
* `same23_needs_window`: `pairK 1` and two terms asserting nothing are one seed-23 result, two
  seed-22 results, and not related by `WdpBatch4.Same23`.
* `loops_and_two_way_do_not_fix_the_cost`: `triTwelve` costs 12 and `triSix` 6 with equal
  loops and two-way sums.
* `adding_a_term_raises_the_cost`: with no hypothesis that the starting state asserts the
  fewest, one change moves the cost from 2 to `3 + 2k`.
* `four_single_terms_do_not_find_the_fewest`: on four terms no single raising (up or down)
  lowers `phi`, a pair of raisings lowers it by two.
* `fewest_two_fixtures`, `fewest_step_fixture`: both sides of `fewest_two_iff`, the need for
  its no-pair hypothesis, and a change meeting the bound of `fewest_step_cost_le`.
* `phi_cost_without_fewest`: `Cost3 G (phi G)` holds for a state that does not assert the
  fewest, so `phi_cost_step_le` covers states that `fewest_step_cost_le` does not.
* `rewriting_fixture`: two loops on different terms are one result only up to rewriting.
* `two_additions_not_undone22`: the two additions of `two_additions_undo3` change the seed-22
  result.
-/

namespace WitnessedDifference.GaugeCostDistance

open PairExcessCost

/-! ## Helpers on lists and on the imported carrier -/

/-- A map keeps the count of `a` at its image when no other element of the list is sent to the
image of `a`. -/
theorem count_map_injOn {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (a : α)
    (l : List α) (hf : ∀ c ∈ l, f c = f a → c = a) : (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have ht := ih fun d hd => hf d (List.mem_cons_of_mem c hd)
    by_cases e : f c = f a
    · have ec : c = a := hf c List.mem_cons_self e
      subst ec
      rw [List.map_cons, count_cons_same, count_cons_same, ht]
    · have ec : c ≠ a := fun h => e (congrArg f h)
      rw [List.map_cons, count_cons_diff _ e, count_cons_diff _ ec, ht]

/-- A one-to-one map keeps the count of an element at its image. -/
theorem count_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) (a : α) (l : List α) :
    (l.map f).count (f a) = l.count a :=
  count_map_injOn a l fun c _ e => hf c a e

/-- Deleting commutes with a map that sends no other atom of the list to the image of `a`. -/
theorem map_del_injOn {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (a : α) :
    ∀ l : List α, (∀ c ∈ l, f c = f a → c = a) → (del a l).map f = del (f a) (l.map f) := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons c t ih =>
    intro hf
    have ht := ih fun d hd => hf d (List.mem_cons_of_mem c hd)
    by_cases e : f c = f a
    · have ec : c = a := hf c List.mem_cons_self e
      rw [List.map_cons, e, del_cons_self, ec, del_cons_self]
    · have ec : c ≠ a := fun h => e (congrArg f h)
      rw [List.map_cons, del_cons_ne _ e, del_cons_ne _ ec, List.map_cons, ht]

/-- An atom of the pairs taken out is an atom of the list. -/
theorem mem_of_mem_together {l : List Atom} {b : Atom} (h : b ∈ together l) : b ∈ l :=
  (perm_split l).symm.subset (List.mem_append.2 (Or.inr h))

/-- The plain state of a well-formed state is well formed. -/
theorem plainSt_wf {G : St} (hw : G.WF) : G.plainSt.WF :=
  fun a ha => hw a (mem_of_mem_plain ha)

/-- Well-formedness of a list with one more atom in front. -/
theorem wf_cons (n : Nat) (a : Atom) (l : List Atom) :
    St.WF ⟨n, a :: l⟩ ↔ (a.x < n ∧ a.y < n) ∧ St.WF ⟨n, l⟩ :=
  List.forall_mem_cons

/-- An atom and its partner in front of a list leave the plain part as it was, up to order. -/
theorem plain_pair_perm (a : Atom) (A : List Atom) :
    (plain (a :: a.partner :: A)).Perm (plain A) :=
  (plain_perm (List.perm_append_comm (l₁ := [a, a.partner]) (l₂ := A))).trans
    (plain_append_together (Together.cons a Together.nil))

/-- A sequence of `k` changes from the empty state ends at a state with `phi` at most `k`. -/
theorem phi_le_of_reach_empty {H : St} {k : Nat} (r : Reach empty H k) : phi H ≤ k := by
  have h := r.phi_le
  rwa [phi_empty, Nat.zero_add] at h

/-- Along a sequence of `k` changes the size moves by a number with the parity of `k`. -/
theorem reach_size_parity {G H : St} {k : Nat} (r : Reach G H k) :
    H.size % 2 = (G.size + k) % 2 := by
  induction r with
  | refl => rfl
  | step _ st ih => rcases st.size_step with ⟨e, _⟩ | e <;> omega

/-- A map of atoms that commutes with the partner and is one-to-one on a partner-closed class
of atoms carries the plain part of a list from that class to the plain part of its image. -/
theorem plain_map_inj (F : Atom → Atom) (P : Atom → Prop)
    (hF : ∀ a, (F a).partner = F a.partner) (hP : ∀ a, P a → P a.partner)
    (inj : ∀ a b, P a → P b → F a = F b → a = b) :
    ∀ l : List Atom, (∀ a ∈ l, P a) → plain (l.map F) = (plain l).map F
  | [], _ => rfl
  | a :: t, hl => by
    have ht : ∀ b ∈ t, P b := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ha : P a.partner := hP a (hl a List.mem_cons_self)
    have ih := plain_map_inj F P hF hP inj t ht
    have hpl : ∀ c ∈ plain t, P c := fun c hc => ht c (mem_of_mem_plain hc)
    have back : F a.partner ∈ (plain t).map F → a.partner ∈ plain t := fun m =>
      (List.mem_map.1 m).elim fun c hc => inj c a.partner (hpl c hc.1) ha hc.2 ▸ hc.1
    rw [List.map_cons, plain_cons, plain_cons, ih, hF]
    by_cases hm : a.partner ∈ plain t
    · rw [if_pos (List.mem_map_of_mem hm), if_pos hm]
      exact (map_del_injOn a.partner (plain t)
        (fun c hc e => inj c a.partner (hpl c hc) ha e)).symm
    · rw [if_neg (fun m => hm (back m)), if_neg hm, List.map_cons]

/-! ## Seed 22: the generated sameness at a fixed writing -/

/-- The sameness generated at a fixed writing by rearranging the list of atoms and by one more
`x r y` together with one more `x s y` on two present terms, closed under symmetry and
transitivity. -/
inductive Gen : St → St → Prop
  | perm {G H : St} : G.n = H.n → G.A.Perm H.A → Gen G H
  | pair (G : St) (x y : Nat) (hx : x < G.n) (hy : y < G.n) :
      Gen G ⟨G.n, ⟨.r, x, y⟩ :: ⟨.s, x, y⟩ :: G.A⟩
  | symm {G H : St} : Gen G H → Gen H G
  | trans {G H K : St} : Gen G H → Gen H K → Gen G K

/-- `Gen` is the least symmetric and transitive relation with its two generating clauses: a
symmetric and transitive `R` that holds for rearrangements and for one pair asserted together
holds wherever `Gen` does. -/
theorem Gen.closure_le {R : St → St → Prop} (sy : ∀ {G H : St}, R G H → R H G)
    (tr : ∀ {G H K : St}, R G H → R H K → R G K)
    (hperm : ∀ {G H : St}, G.n = H.n → G.A.Perm H.A → R G H)
    (hpair : ∀ (G : St) (x y : Nat), x < G.n → y < G.n →
      R G ⟨G.n, ⟨.r, x, y⟩ :: ⟨.s, x, y⟩ :: G.A⟩) :
    ∀ {G H : St}, Gen G H → R G H := by
  intro G H h
  induction h with
  | perm hn hp => exact hperm hn hp
  | pair G x y hx hy => exact hpair G x y hx hy
  | symm _ ih => exact sy ih
  | trans _ _ ih1 ih2 => exact tr ih1 ih2

/-- The generated sameness of seed 22 keeps the term count and the plain part. -/
theorem Gen.same {G H : St} (h : Gen G H) : Same G H :=
  Gen.closure_le (R := Same) Same.symm Same.trans (fun hn hp => ⟨hn, plain_perm hp⟩)
    (fun G x y _ _ => ⟨rfl, (plain_pair_perm ⟨.r, x, y⟩ G.A).symm⟩) h

/-- One atom between present terms and its partner, put in front of any list, stay in the
generated sameness, whichever of the two relations the atom is in. -/
theorem gen_pair (n : Nat) (a : Atom) (ha : a.x < n ∧ a.y < n) (A : List Atom) :
    Gen ⟨n, A⟩ ⟨n, a :: a.partner :: A⟩ := by
  obtain ⟨q, x, y⟩ := a
  cases q
  · exact Gen.pair ⟨n, A⟩ x y ha.1 ha.2
  · exact (Gen.pair ⟨n, A⟩ x y ha.1 ha.2).trans (Gen.perm rfl (List.Perm.swap _ _ _))

/-- Pairs asserted together are taken out one pair at a time. -/
theorem gen_strip {n : Nat} {M : List Atom} (hM : Together M)
    (hw : ∀ a ∈ M, a.x < n ∧ a.y < n) : ∀ X : List Atom, Gen ⟨n, X ++ M⟩ ⟨n, X⟩ := by
  induction hM with
  | nil => exact fun X => Gen.perm rfl (by rw [List.append_nil])
  | @cons a M' _ ih =>
    intro X
    have later : Gen ⟨n, X ++ [a, a.partner] ++ M'⟩ ⟨n, X ++ [a, a.partner]⟩ :=
      ih (fun b hb => hw b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) _
    have first : Gen ⟨n, X⟩ ⟨n, X ++ [a, a.partner]⟩ :=
      (gen_pair n a (hw a List.mem_cons_self) X).trans
        (Gen.perm rfl (List.perm_append_comm (l₁ := [a, a.partner]) (l₂ := X)))
    rw [List.append_assoc] at later
    exact later.trans first.symm

/-- A well-formed state is, by the generated sameness, its plain state. -/
theorem gen_plain {G : St} (hw : G.WF) : Gen G G.plainSt :=
  (Gen.perm (G := G) (H := ⟨G.n, plain G.A ++ together G.A⟩) rfl (perm_split G.A)).trans
    (gen_strip (together_together G.A) (fun a ha => hw a (mem_of_mem_together ha)) (plain G.A))

/-- On well-formed states the generated sameness of seed 22 is `PairExcessCost.Same`. -/
theorem gen_iff_same {G H : St} (hG : G.WF) (hH : H.WF) : Gen G H ↔ Same G H :=
  ⟨Gen.same, fun h =>
    (gen_plain hG).trans
      ((Gen.perm (G := G.plainSt) (H := H.plainSt) h.1 h.2).trans (gen_plain hH).symm)⟩

/-- The generated sameness keeps well-formedness, both ways. -/
theorem Gen.wf_iff {G H : St} (h : Gen G H) : G.WF ↔ H.WF :=
  Gen.closure_le (R := fun G H => G.WF ↔ H.WF) Iff.symm Iff.trans
    (fun hn hp => ⟨fun hw a ha => hn ▸ hw a (hp.mem_iff.2 ha),
      fun hw a ha => hn ▸ hw a (hp.mem_iff.1 ha)⟩)
    (fun G x y hx hy => by
      rw [wf_cons, wf_cons]
      exact ⟨fun hw => ⟨⟨hx, hy⟩, ⟨hx, hy⟩, hw⟩, fun hw => hw.2.2⟩) h

/-! ## Seed 22: exchanging the two relations -/

/-- The two relations exchanged: every atom replaced by its partner. -/
def swap (G : St) : St := ⟨G.n, G.A.map Atom.partner⟩

/-- The exchange carries the plain part to the plain part. -/
theorem plain_swap (l : List Atom) : plain (l.map Atom.partner) = (plain l).map Atom.partner :=
  plain_map_inj Atom.partner (fun _ => True) (fun _ => rfl) (fun _ _ => trivial)
    (fun _ _ _ _ h => Atom.partner_inj h) l (fun _ _ => trivial)

/-- Exchanging twice gives the state back. -/
theorem swap_swap (G : St) : swap (swap G) = G := by
  have back : ∀ l : List Atom, (l.map Atom.partner).map Atom.partner = l := fun l => by
    rw [List.map_map]
    exact (List.map_congr_left fun a _ => Atom.partner_partner a).trans (List.map_id l)
  exact congrArg (St.mk G.n) (back G.A)

/-- After the exchange an atom is asserted as often as its partner was. -/
theorem count_swap (G : St) (a : Atom) : (swap G).A.count a = G.A.count a.partner := by
  have h := count_map_inj (f := Atom.partner) (fun _ _ e => Atom.partner_inj e) a.partner G.A
  rwa [Atom.partner_partner] at h

/-- The exchange turns every excess into its negative. -/
theorem excess_swap (G : St) (x y : Nat) : excess (swap G) x y = - excess G x y := by
  unfold excess
  rw [count_swap, count_swap]
  exact (Int.neg_sub _ _).symm

/-- The exchange keeps the cost. -/
theorem phi_swap (G : St) : phi (swap G) = phi G := by
  simp only [phi, swap, plain_swap, List.length_map]

/-- The exchange keeps the seed-22 sameness. -/
theorem same_swap {G H : St} (h : Same G H) : Same (swap G) (swap H) :=
  same_iff_excess.2 ⟨h.1, fun x y => by
    rw [excess_swap, excess_swap, (same_iff_excess.1 h).2 x y]⟩

/-- The exchange keeps the sameness, both ways. -/
theorem same_swap_iff {G H : St} : Same G H ↔ Same (swap G) (swap H) :=
  ⟨same_swap, fun h => swap_swap G ▸ swap_swap H ▸ same_swap h⟩

/-- The exchange keeps well-formedness. -/
theorem swap_wf {G : St} (hw : G.WF) : (swap G).WF :=
  List.forall_mem_map.2 hw

/-- The exchange of a state with one atom removed. -/
theorem swap_remove (G : St) (a : Atom) : swap (G.remove a) = (swap G).remove a.partner :=
  congrArg (St.mk G.n) (map_del_injOn a G.A fun _ _ e => Atom.partner_inj e)

/-- The exchange of a state with two terms identified. -/
theorem swap_identify (G : St) (u v : Nat) : swap (G.identify u v) = (swap G).identify u v := by
  show (⟨G.n - 1, (G.A.map (Atom.mapT (glue G.n u v))).map Atom.partner⟩ : St) =
    ⟨G.n - 1, (G.A.map Atom.partner).map (Atom.mapT (glue G.n u v))⟩
  rw [List.map_map, List.map_map]
  rfl

/-- The exchange carries every change to a change of the same kind. -/
theorem step_swap {G H : St} (st : Step G H) : Step (swap G) (swap H) := by
  cases st with
  | addTerm => exact Step.addTerm (swap G)
  | add a hx hy => exact Step.add (swap G) a.partner hx hy
  | remove a ha =>
    exact swap_remove G a ▸ Step.remove (swap G) a.partner (List.mem_map_of_mem ha)
  | identify u v hu hv huv =>
    exact swap_identify G u v ▸ Step.identify (swap G) u v hu hv huv

/-- The exchange carries a sequence of changes to a sequence of the same length. -/
theorem reach_swap {G H : St} {k : Nat} (r : Reach G H k) : Reach (swap G) (swap H) k := by
  induction r with
  | refl => exact Reach.refl _
  | step _ st ih => exact Reach.step ih (step_swap st)

/-! ## Seed 22: rewriting the terms -/

/-- `f` rewrites the terms `0 … n − 1` one to one, with inverse `g` on them. -/
structure IsRw (n : Nat) (f g : Nat → Nat) : Prop where
  f_lt : ∀ x, x < n → f x < n
  g_lt : ∀ x, x < n → g x < n
  gf : ∀ x, x < n → g (f x) = x
  fg : ∀ x, x < n → f (g x) = x

/-- Leaving every term as written is a rewriting. -/
theorem IsRw.id (n : Nat) : IsRw n id id :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The inverse of a rewriting is a rewriting. -/
theorem IsRw.symm {n : Nat} {f g : Nat → Nat} (h : IsRw n f g) : IsRw n g f :=
  ⟨h.g_lt, h.f_lt, h.fg, h.gf⟩

/-- A rewriting is one to one on the present terms. -/
theorem IsRw.inj {n : Nat} {f g : Nat → Nat} (h : IsRw n f g) {x y : Nat} (hx : x < n)
    (hy : y < n) (e : f x = f y) : x = y :=
  (h.gf x hx).symm.trans ((congrArg g e).trans (h.gf y hy))

/-- The state with its terms rewritten by `f`. -/
def rename (G : St) (f : Nat → Nat) : St := ⟨G.n, G.A.map (Atom.mapT f)⟩

/-- Rewriting an atom between present terms and rewriting back gives the atom. -/
theorem mapT_cancel {n : Nat} {f g : Nat → Nat} (h : IsRw n f g) {a : Atom}
    (ha : a.x < n ∧ a.y < n) : (a.mapT f).mapT g = a := by
  obtain ⟨q, x, y⟩ := a
  show (⟨q, g (f x), g (f y)⟩ : Atom) = ⟨q, x, y⟩
  rw [h.gf x ha.1, h.gf y ha.2]

/-- A rewriting is one to one on atoms between present terms. -/
theorem mapT_inj {n : Nat} {f g : Nat → Nat} (h : IsRw n f g) {a b : Atom}
    (ha : a.x < n ∧ a.y < n) (hb : b.x < n ∧ b.y < n) (e : a.mapT f = b.mapT f) : a = b :=
  (mapT_cancel h ha).symm.trans ((congrArg (Atom.mapT g) e).trans (mapT_cancel h hb))

/-- A rewriting carries the plain part along. -/
theorem plain_rename {n : Nat} {f g : Nat → Nat} (h : IsRw n f g) (l : List Atom)
    (hl : ∀ a ∈ l, a.x < n ∧ a.y < n) :
    plain (l.map (Atom.mapT f)) = (plain l).map (Atom.mapT f) :=
  plain_map_inj (Atom.mapT f) (fun a => a.x < n ∧ a.y < n) (fun _ => rfl) (fun _ h => h)
    (fun _ _ ha hb e => mapT_inj h ha hb e) l hl

/-- A rewriting keeps well-formedness. -/
theorem rename_wf {G : St} {f g : Nat → Nat} (h : IsRw G.n f g) (hw : G.WF) :
    (rename G f).WF :=
  List.forall_mem_map.2 fun c hc => ⟨h.f_lt c.x (hw c hc).1, h.f_lt c.y (hw c hc).2⟩

/-- A rewriting keeps the seed-22 cost. -/
theorem phi_rename {G : St} {f g : Nat → Nat} (hf : IsRw G.n f g) (hw : G.WF) :
    phi (rename G f) = phi G := by
  simp only [phi, rename]
  rw [plain_rename hf G.A hw, List.length_map]

/-- A rewriting keeps the seed-22 sameness of well-formed states. -/
theorem same_rename {G H : St} {f g : Nat → Nat} (h : Same G H) (hf : IsRw G.n f g)
    (hG : G.WF) (hH : H.WF) : Same (rename G f) (rename H f) :=
  ⟨h.1, by
    show (plain (G.A.map (Atom.mapT f))).Perm (plain (H.A.map (Atom.mapT f)))
    rw [plain_rename hf G.A hG, plain_rename (h.1 ▸ hf) H.A hH]
    exact h.2.map _⟩

/-- A rewriting keeps the count of every atom between present terms. -/
theorem count_mapT_injOn {n : Nat} {f g : Nat → Nat} (h : IsRw n f g) (q : Rel) {x y : Nat}
    (hx : x < n) (hy : y < n) :
    ∀ l : List Atom, (∀ a ∈ l, a.x < n ∧ a.y < n) →
      (l.map (Atom.mapT f)).count ⟨q, f x, f y⟩ = l.count ⟨q, x, y⟩ :=
  fun l hl => count_map_injOn (f := Atom.mapT f) ⟨q, x, y⟩ l
    fun c hc e => mapT_inj h (hl c hc) ⟨hx, hy⟩ e

/-- A rewriting carries the excess along. -/
theorem excess_rename {G : St} {f g : Nat → Nat} (h : IsRw G.n f g) (hw : G.WF) {x y : Nat}
    (hx : x < G.n) (hy : y < G.n) : excess (rename G f) (f x) (f y) = excess G x y := by
  show ((G.A.map (Atom.mapT f)).count ⟨.r, f x, f y⟩ : Int) -
    ((G.A.map (Atom.mapT f)).count ⟨.s, f x, f y⟩ : Int) = excess G x y
  rw [count_mapT_injOn h .r hx hy G.A hw, count_mapT_injOn h .s hx hy G.A hw]
  rfl

/-- The table after a rewriting, read at two present terms, is the table before it at the
terms they were rewritten from. -/
theorem excess_rename_inv {G : St} {f g : Nat → Nat} (h : IsRw G.n f g) (hw : G.WF)
    {u v : Nat} (hu : u < G.n) (hv : v < G.n) :
    excess (rename G f) u v = excess G (g u) (g v) := by
  have e := excess_rename h hw (h.g_lt u hu) (h.g_lt v hv)
  rwa [h.fg u hu, h.fg v hv] at e

/-- Seed-22 sameness, writing included: some rewriting of `G` has the same result as `H`. -/
def SameW (G H : St) : Prop := ∃ f g, IsRw G.n f g ∧ Same (rename G f) H

/-- A map fixing every atom of a list fixes the list. -/
theorem map_eq_self {F : Atom → Atom} :
    ∀ l : List Atom, (∀ a ∈ l, F a = a) → l.map F = l :=
  fun l h => (List.map_congr_left h).trans (List.map_id l)

/-- Rewriting by the identity changes nothing. -/
theorem rename_id (G : St) : rename G id = G :=
  congrArg (St.mk G.n) (map_eq_self G.A fun _ _ => rfl)

/-- Rewriting a well-formed state and then rewriting back gives the state. -/
theorem rename_rename {G : St} {f g : Nat → Nat} (h : IsRw G.n f g) (hw : G.WF) :
    rename (rename G f) g = G :=
  congrArg (St.mk G.n)
    ((List.map_map ..).trans (map_eq_self G.A fun a ha => mapT_cancel h (hw a ha)))

/-- Sameness at a fixed writing is sameness with rewriting allowed. -/
theorem sameW_of_same {G H : St} (h : Same G H) : SameW G H :=
  ⟨id, id, IsRw.id _, (rename_id G).symm ▸ h⟩

/-- Seed 22, writing included: the fewest changes from the empty state to the result of a
well-formed `G`, taken up to rewriting of the terms, is still `phi G`. -/
theorem fewest_changes_every_writing {G : St} (hw : G.WF) :
    (∃ H, SameW H G ∧ Reach empty H (phi G)) ∧
      ∀ H k, SameW H G → Reach empty H k → phi G ≤ k :=
  ⟨(fewest_changes hw).1.elim fun H hH => ⟨H, sameW_of_same hH.1, hH.2⟩,
    fun H k ⟨f, _, hr, s⟩ r =>
      calc phi G = phi (rename H f) := s.phi.symm
        _ = phi H := phi_rename hr (r.wf empty_wf)
        _ ≤ k := phi_le_of_reach_empty r⟩

/-! ## Raising a term -/

/-- The atoms raising `x` adds among the terms `0 … k − 1`: `x r y` and `y s x` for every
`y ≠ x`. -/
def raiseAtoms (x : Nat) : Nat → List Atom
  | 0 => []
  | k + 1 => if k = x then raiseAtoms x k else ⟨.r, x, k⟩ :: ⟨.s, k, x⟩ :: raiseAtoms x k

/-- Raising the term `x`. -/
def raise (G : St) (x : Nat) : St := ⟨G.n, raiseAtoms x G.n ++ G.A⟩

/-- Raising `x` `m` times. -/
def raiseN (G : St) (x : Nat) : Nat → St
  | 0 => G
  | m + 1 => raise (raiseN G x m) x

/-- Every term `x < k` raised `f x` times. -/
def raiseTo (G : St) (f : Nat → Nat) : Nat → St
  | 0 => G
  | k + 1 => raiseN (raiseTo G f k) k (f k)

/-- Unfolding of `raiseAtoms` at the raised term itself. -/
theorem raiseAtoms_same {x k : Nat} (hk : k = x) : raiseAtoms x (k + 1) = raiseAtoms x k :=
  if_pos hk

/-- Unfolding of `raiseAtoms` at another term. -/
theorem raiseAtoms_other {x k : Nat} (hk : ¬ k = x) :
    raiseAtoms x (k + 1) = ⟨.r, x, k⟩ :: ⟨.s, k, x⟩ :: raiseAtoms x k :=
  if_neg hk

/-- The cell of `raiseAtoms x k` at `(u, v)` in relation `r`: one atom when `u = x`, `v < k`
and `v ≠ x`, none otherwise. -/
theorem count_raiseAtoms_r (x u v : Nat) :
    ∀ k, (raiseAtoms x k).count ⟨.r, u, v⟩ =
      if u = x then (if v < k then (if v = x then 0 else 1) else 0) else 0
  | 0 => by
    show 0 = _
    repeat' split
    all_goals omega
  | k + 1 => by
    have ih := count_raiseAtoms_r x u v k
    by_cases hk : k = x
    · rw [raiseAtoms_same hk, ih]
      repeat' split
      all_goals omega
    · rw [raiseAtoms_other hk, count_cons_if, count_cons_if, ih, atom_ite, atom_ite,
        if_pos rfl, if_neg (show Rel.s ≠ Rel.r by decide)]
      repeat' split
      all_goals omega

/-- The cell of `raiseAtoms x k` at `(u, v)` in relation `s`: one atom when `v = x`, `u < k`
and `u ≠ x`, none otherwise. -/
theorem count_raiseAtoms_s (x u v : Nat) :
    ∀ k, (raiseAtoms x k).count ⟨.s, u, v⟩ =
      if v = x then (if u < k then (if u = x then 0 else 1) else 0) else 0
  | 0 => by
    show 0 = _
    repeat' split
    all_goals omega
  | k + 1 => by
    have ih := count_raiseAtoms_s x u v k
    by_cases hk : k = x
    · rw [raiseAtoms_same hk, ih]
      repeat' split
      all_goals omega
    · rw [raiseAtoms_other hk, count_cons_if, count_cons_if, ih, atom_ite, atom_ite,
        if_neg (show Rel.r ≠ Rel.s by decide), if_pos rfl]
      repeat' split
      all_goals omega

/-- Raising `x` moves the excess at two present terms `u, v` by `[u = x] − [v = x]`: up by one
on `(x, y)`, down by one on `(y, x)`, unchanged on loops and elsewhere. -/
theorem excess_raise (G : St) (x u v : Nat) (hu : u < G.n) (hv : v < G.n) :
    excess (raise G x) u v =
      excess G u v + (if u = x then (1 : Int) else 0) - (if v = x then (1 : Int) else 0) := by
  unfold excess raise
  simp only [List.count_append, count_raiseAtoms_r, count_raiseAtoms_s]
  repeat' split
  all_goals omega

/-- Raising keeps the number of terms. -/
theorem raiseN_n (G : St) (x : Nat) : ∀ m, (raiseN G x m).n = G.n
  | 0 => rfl
  | m + 1 => raiseN_n G x m

/-- Raising several terms keeps the number of terms. -/
theorem raiseTo_n (G : St) (f : Nat → Nat) : ∀ k, (raiseTo G f k).n = G.n
  | 0 => rfl
  | k + 1 => (raiseN_n (raiseTo G f k) k (f k)).trans (raiseTo_n G f k)

/-- Raising `x` `m` times moves the excess at two present terms by `m [u = x] − m [v = x]`. -/
theorem excess_raiseN (G : St) (x : Nat) :
    ∀ m u v, u < G.n → v < G.n →
      excess (raiseN G x m) u v =
        excess G u v + (if u = x then (m : Int) else 0) - (if v = x then (m : Int) else 0)
  | 0, u, v, _, _ => by
    show excess G u v = _
    repeat' split
    all_goals omega
  | m + 1, u, v, hu, hv => by
    have one := excess_raise (raiseN G x m) x u v ((raiseN_n G x m).symm ▸ hu)
      ((raiseN_n G x m).symm ▸ hv)
    rw [excess_raiseN G x m u v hu hv] at one
    refine one.trans ?_
    repeat' split
    all_goals omega

/-- A table value read below `k + 1` is the value read below `k` plus the value at `k`. -/
theorem ite_lt_succ (f : Nat → Nat) (u k : Nat) :
    (if u < k + 1 then (f u : Int) else 0) =
      (if u < k then (f u : Int) else 0) + (if u = k then (f k : Int) else 0) := by
  rcases Nat.lt_trichotomy u k with h | h | h
  · rw [if_pos (Nat.lt_succ_of_lt h), if_pos h, if_neg (Nat.ne_of_lt h), Int.add_zero]
  · subst h
    rw [if_pos (Nat.lt_succ_self u), if_neg (Nat.lt_irrefl u), if_pos rfl, Int.zero_add]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.add_zero]

/-- Raising every `x < k` `f x` times moves the excess at two present terms by the raisings
of `u` minus those of `v`, counted below `k`. -/
theorem excess_raiseTo (G : St) (f : Nat → Nat) :
    ∀ k u v, u < G.n → v < G.n →
      excess (raiseTo G f k) u v =
        excess G u v + (if u < k then (f u : Int) else 0) - (if v < k then (f v : Int) else 0) := by
  intro k
  induction k with
  | zero =>
    intro u v _ _
    rw [if_neg (Nat.not_lt_zero u), if_neg (Nat.not_lt_zero v), Int.add_zero, Int.sub_zero]
    rfl
  | succ k ih =>
    intro u v hu hv
    have top := excess_raiseN (raiseTo G f k) k (f k) u v ((raiseTo_n G f k).symm ▸ hu)
      ((raiseTo_n G f k).symm ▸ hv)
    rw [ih u v hu hv] at top
    rw [ite_lt_succ f u k, ite_lt_succ f v k]
    exact top.trans (by omega)

/-- Every term `x` raised `f x` times: the excess at two present terms moves by `f u − f v`. -/
theorem excess_raiseTo_all (G : St) (f : Nat → Nat) (u v : Nat) (hu : u < G.n) (hv : v < G.n) :
    excess (raiseTo G f G.n) u v = excess G u v + (f u : Int) - (f v : Int) := by
  rw [excess_raiseTo G f G.n u v hu hv, if_pos hu, if_pos hv]

/-- A count read off a nested choice is positive only on the chosen branch. -/
theorem of_pos_ite {p : Prop} [Decidable p] {m : Nat} (h : 0 < (if p then m else 0)) :
    p ∧ 0 < m := by
  by_cases hp : p
  · exact ⟨hp, by rwa [if_pos hp] at h⟩
  · rw [if_neg hp] at h
    exact absurd h (Nat.lt_irrefl 0)

/-- Every atom that raising `x` adds has `x` at one end and a term below `k` at the other. -/
theorem mem_raiseAtoms {x : Nat} :
    ∀ {k : Nat} {a : Atom}, a ∈ raiseAtoms x k → (a.x = x ∧ a.y < k) ∨ (a.x < k ∧ a.y = x) := by
  intro k a h
  have pos := count_pos_of_mem h
  obtain ⟨q, u, v⟩ := a
  cases q
  · rw [count_raiseAtoms_r] at pos
    have at_x := of_pos_ite pos
    exact Or.inl ⟨at_x.1, (of_pos_ite at_x.2).1⟩
  · rw [count_raiseAtoms_s] at pos
    have at_x := of_pos_ite pos
    exact Or.inr ⟨(of_pos_ite at_x.2).1, at_x.1⟩

/-- Raising a present term keeps well-formedness. -/
theorem raise_wf {G : St} {x : Nat} (hx : x < G.n) (hw : G.WF) : (raise G x).WF :=
  List.forall_mem_append.2 ⟨fun _ ha => (mem_raiseAtoms ha).elim
    (fun h => ⟨h.1 ▸ hx, h.2⟩) (fun h => ⟨h.1, h.2 ▸ hx⟩), hw⟩

/-- Raising a present term several times keeps well-formedness. -/
theorem raiseN_wf {G : St} {x : Nat} (hx : x < G.n) (hw : G.WF) : ∀ m, (raiseN G x m).WF
  | 0 => hw
  | m + 1 => raise_wf ((raiseN_n G x m).symm ▸ hx) (raiseN_wf hx hw m)

/-- Raising present terms keeps well-formedness. -/
theorem raiseTo_wf {G : St} (f : Nat → Nat) (hw : G.WF) :
    ∀ k, k ≤ G.n → (raiseTo G f k).WF
  | 0, _ => hw
  | k + 1, hk =>
    raiseN_wf ((raiseTo_n G f k).symm ▸ hk) (raiseTo_wf f hw k (Nat.le_of_lt hk)) (f k)

/-- Up to the raised term, raising adds two atoms per term. -/
theorem length_raiseAtoms_le (x : Nat) : ∀ k, k ≤ x → (raiseAtoms x k).length = 2 * k := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    rw [raiseAtoms_other (Nat.ne_of_lt hk), List.length_cons, List.length_cons,
      ih (Nat.le_of_lt hk)]
    omega

/-- Past the raised term, raising adds two atoms per term but the raised one. -/
theorem length_raiseAtoms_gt (x : Nat) :
    ∀ k, x < k → (raiseAtoms x k).length + 2 = 2 * k := by
  intro k
  induction k with
  | zero => exact fun h => absurd h (Nat.not_lt_zero x)
  | succ k ih =>
    intro hk
    by_cases e : k = x
    · rw [raiseAtoms_same e, length_raiseAtoms_le x k (Nat.le_of_eq e)]
      omega
    · have below := ih (by omega)
      rw [raiseAtoms_other e, List.length_cons, List.length_cons]
      omega

/-- Raising `x` among `k` terms adds `2k` atoms, less two when `x < k`. -/
theorem length_raiseAtoms (x : Nat) :
    ∀ k, (raiseAtoms x k).length + (if x < k then 2 else 0) = 2 * k := fun k => by
  by_cases h : x < k
  · rw [if_pos h]
    exact length_raiseAtoms_gt x k h
  · rw [if_neg h]
    exact length_raiseAtoms_le x k (Nat.le_of_not_lt h)

/-- Raising a present term adds `2 (n − 1)` atoms, an even number. -/
theorem raise_size (G : St) (x : Nat) (hx : x < G.n) :
    (raise G x).size = G.size + 2 * (G.n - 1) := by
  have added := length_raiseAtoms_gt x G.n hx
  show G.n + (raiseAtoms x G.n ++ G.A).length = G.n + G.A.length + 2 * (G.n - 1)
  rw [List.length_append]
  omega

/-- A well-formed state has no atom at a pair with a term that is not there. -/
theorem count_out {G : St} (hw : G.WF) (q : Rel) {u v : Nat} (h : G.n ≤ u ∨ G.n ≤ v) :
    G.A.count ⟨q, u, v⟩ = 0 :=
  count_eq_zero_of_not_mem fun m => by
    have inside : u < G.n ∧ v < G.n := hw ⟨q, u, v⟩ m
    omega

/-- A well-formed state asserts nothing at a pair with a term that is not there. -/
theorem excess_out {G : St} (hw : G.WF) {u v : Nat} (h : G.n ≤ u ∨ G.n ≤ v) :
    excess G u v = 0 := by
  unfold excess
  rw [count_out hw .r h, count_out hw .s h]
  rfl

/-! ## Seed 23: the sameness at a fixed writing -/

/-- The sameness the seed-23 clauses generate at a fixed writing: the seed-22 generated
sameness `Gen`, or one present term raised, closed under symmetry and transitivity. -/
inductive Gen3 : St → St → Prop
  | gen {G H : St} : Gen G H → Gen3 G H
  | raise (G : St) (x : Nat) (hx : x < G.n) : Gen3 G (raise G x)
  | symm {G H : St} : Gen3 G H → Gen3 H G
  | trans {G H K : St} : Gen3 G H → Gen3 H K → Gen3 G K

/-- `Gen3` is the least symmetric and transitive relation containing `Gen` and the raising of
one present term. -/
theorem Gen3.closure_le {R : St → St → Prop} (sy : ∀ {G H : St}, R G H → R H G)
    (tr : ∀ {G H K : St}, R G H → R H K → R G K)
    (hgen : ∀ {G H : St}, Gen G H → R G H)
    (hraise : ∀ (G : St) (x : Nat), x < G.n → R G (GaugeCostDistance.raise G x)) :
    ∀ {G H : St}, Gen3 G H → R G H := by
  intro G H h
  induction h with
  | gen g => exact hgen g
  | raise G x hx => exact hraise G x hx
  | symm _ ih => exact sy ih
  | trans _ _ ih1 ih2 => exact tr ih1 ih2

/-- Seed-23 sameness at a fixed writing: equally many terms, and excesses differing by
`g x − g y` at every pair of present terms, for one whole number `g x` per term. -/
def Same3 (G H : St) : Prop :=
  G.n = H.n ∧ ∃ g : Nat → Int, ∀ x y, x < G.n → y < G.n →
    excess G x y = excess H x y + (g x - g y)

/-- Bridge to `MarkedGaugeTransport.SameFixed` (no filled triples): `Same3` is equal term count
together with equal root-0 normal forms of the two excess tables on the present terms. -/
theorem same3_iff_sameFixed {G H : St} :
    Same3 G H ↔ G.n = H.n ∧ MarkedGaugeTransport.SameFixed G.n (excess H) (excess G) [] [] := by
  rw [MarkedGaugeTransport.same_fixed_iff_gradient]
  constructor
  · rintro ⟨hn, g, hg⟩
    refine ⟨hn, rfl, g, fun x y hx hy => ?_⟩
    have := hg x y hx hy
    omega
  · rintro ⟨hn, _, g, hg⟩
    refine ⟨hn, g, fun x y hx hy => ?_⟩
    have := hg x y hx hy
    omega

/-- `Same3` is reflexive: a table has its own normal form. -/
theorem Same3.refl (G : St) : Same3 G G :=
  same3_iff_sameFixed.2 ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

/-- `Same3` is symmetric: equality of normal forms is. -/
theorem Same3.symm {G H : St} (h : Same3 G H) : Same3 H G :=
  let ⟨hn, sf⟩ := same3_iff_sameFixed.1 h
  same3_iff_sameFixed.2 ⟨hn.symm, rfl, fun x y hx hy => (sf.2 x y (hn ▸ hx) (hn ▸ hy)).symm⟩

/-- `Same3` is transitive: equality of normal forms is. -/
theorem Same3.trans {G H K : St} (h1 : Same3 G H) (h2 : Same3 H K) : Same3 G K :=
  let ⟨hn1, sf1⟩ := same3_iff_sameFixed.1 h1
  let ⟨hn2, sf2⟩ := same3_iff_sameFixed.1 h2
  same3_iff_sameFixed.2 ⟨hn1.trans hn2, rfl, fun x y hx hy =>
    (sf2.2 x y (hn1 ▸ hx) (hn1 ▸ hy)).trans (sf1.2 x y hx hy)⟩

/-- The seed-22 sameness is finer. -/
theorem same3_of_same {G H : St} (h : Same G H) : Same3 G H :=
  ⟨h.1, fun _ => 0, fun x y _ _ => by
    rw [(same_iff_excess.1 h).2 x y]
    exact (Int.add_zero _).symm⟩

/-- Raising a term stays in the result. -/
theorem same3_raise (G : St) (x : Nat) : Same3 G (raise G x) :=
  Same3.symm ⟨rfl, fun y => if y = x then 1 else 0, fun u v hu hv =>
    (excess_raise G x u v hu hv).trans (Int.add_sub_assoc _ _ _)⟩

/-- The generated sameness of seed 23 is contained in `Same3`. -/
theorem Gen3.same3 {G H : St} (h : Gen3 G H) : Same3 G H :=
  Gen3.closure_le (R := Same3) Same3.symm Same3.trans (fun g => same3_of_same g.same)
    (fun G x _ => same3_raise G x) h

/-- The seed-23 generated sameness keeps well-formedness, both ways. -/
theorem Gen3.wf_iff {G H : St} (h : Gen3 G H) : G.WF ↔ H.WF :=
  Gen3.closure_le (R := fun G H => G.WF ↔ H.WF) Iff.symm Iff.trans Gen.wf_iff
    (fun _ _ hx => ⟨raise_wf hx, fun hw => (List.forall_mem_append.1 hw).2⟩) h

/-- Every state is related to itself by the generated sameness. -/
theorem Gen3.refl (G : St) : Gen3 G G :=
  Gen3.gen (Gen.perm rfl (List.Perm.refl G.A))

/-- Raising a present term several times stays in the generated sameness. -/
theorem gen3_raiseN (G : St) (x : Nat) (hx : x < G.n) : ∀ m, Gen3 G (raiseN G x m)
  | 0 => Gen3.refl G
  | m + 1 => (gen3_raiseN G x hx m).trans (Gen3.raise _ x ((raiseN_n G x m).symm ▸ hx))

/-- Raising present terms stays in the generated sameness. -/
theorem gen3_raiseTo (G : St) (f : Nat → Nat) : ∀ k, k ≤ G.n → Gen3 G (raiseTo G f k)
  | 0, _ => Gen3.refl G
  | k + 1, hk =>
    (gen3_raiseTo G f k (Nat.le_of_lt hk)).trans
      (gen3_raiseN _ k ((raiseTo_n G f k).symm ▸ hk) (f k))

/-- A whole number at most `g x` for every `x < k`. -/
def lowBound (g : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => min (lowBound g k) (g k)

/-- `lowBound g k` is at most `g x` for every `x < k`. -/
theorem lowBound_le (g : Nat → Int) : ∀ k x, x < k → lowBound g k ≤ g x := by
  intro k
  induction k with
  | zero => exact fun x h => absurd h (Nat.not_lt_zero x)
  | succ k ih =>
    intro x h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with below | rfl
    · exact Int.le_trans (Int.min_le_left _ _) (ih x below)
    · exact Int.min_le_right _ _

/-- `g` moved up to be at least zero on the terms `x < n`, as a number of raisings per term. -/
def lift (g : Nat → Int) (n : Nat) : Nat → Nat := fun x => (g x - lowBound g n).toNat

/-- On the present terms `lift g n` is `g` moved by `lowBound g n`. -/
theorem lift_eq (g : Nat → Int) {n x : Nat} (hx : x < n) :
    (lift g n x : Int) = g x - lowBound g n :=
  Int.toNat_of_nonneg (Int.sub_nonneg_of_le (lowBound_le g n x hx))

/-- Two well-formed states with equally many terms and one table on the present terms are one
seed-22 result: outside the present terms both tables are zero. -/
theorem same_of_window {G K : St} (hG : G.WF) (hK : K.WF) (hn : G.n = K.n)
    (h : ∀ u v, u < G.n → v < G.n → excess G u v = excess K u v) : Same G K :=
  same_iff_excess.2 ⟨hn, fun u v => by
    rcases Nat.lt_or_ge u G.n with hu | hu
    · rcases Nat.lt_or_ge v G.n with hv | hv
      · exact h u v hu hv
      · exact (excess_out hG (Or.inr hv)).trans (excess_out hK (Or.inr (hn ▸ hv))).symm
    · exact (excess_out hG (Or.inl hu)).trans (excess_out hK (Or.inl (hn ▸ hu))).symm⟩

/-- On well-formed states the sameness generated by rearranging, by pairs asserted together
and by raising present terms is `Same3`. -/
theorem gen3_iff_same3 {G H : St} (hG : G.WF) (hH : H.WF) : Gen3 G H ↔ Same3 G H := by
  refine ⟨Gen3.same3, fun ⟨hn, g, hg⟩ => ?_⟩
  have raised := gen3_raiseTo H (lift g H.n) H.n (Nat.le_refl _)
  have hK := raised.wf_iff.1 hH
  have same : Same G (raiseTo H (lift g H.n) H.n) :=
    same_of_window hG hK (hn.trans (raiseTo_n H _ H.n).symm) fun u v hu hv => by
      rw [excess_raiseTo_all H _ u v (hn ▸ hu) (hn ▸ hv), lift_eq g (hn ▸ hu),
        lift_eq g (hn ▸ hv), hg u v hu hv]
      omega
  exact (Gen3.gen ((gen_iff_same hG hK).2 same)).trans raised.symm

/-! ### What the sameness keeps -/

/-- The sameness keeps the excess of every loop on a present term. -/
theorem Same3.loop {G H : St} (h : Same3 G H) {x : Nat} (hx : x < G.n) :
    excess G x x = excess H x x :=
  h.2.elim fun g hg => by rw [hg x x hx hx, Int.sub_self, Int.add_zero]

/-- The sameness keeps every two-way sum `e(x, y) + e(y, x)` on present terms. -/
theorem Same3.twoWay {G H : St} (h : Same3 G H) {x y : Nat} (hx : x < G.n) (hy : y < G.n) :
    excess G x y + excess G y x = excess H x y + excess H y x :=
  h.2.elim fun g hg => by
    rw [hg x y hx hy, hg y x hy hx]
    omega

/-- The sameness keeps every sum around three present terms. -/
theorem Same3.around {G H : St} (h : Same3 G H) {x y z : Nat} (hx : x < G.n) (hy : y < G.n)
    (hz : z < G.n) :
    excess G x y + excess G y z + excess G z x = excess H x y + excess H y z + excess H z x :=
  h.2.elim fun g hg => by
    rw [hg x y hx hy, hg y z hy hz, hg z x hz hx]
    omega

/-- Bridge to `RootGaugeNormalization.ObstructionFree`: a state is the same seed-23 result as
its terms asserting nothing exactly when its excess table passes the finite certificate (zero
loops, zero two-way sums on ascending pairs, zero sums around ascending triples). -/
theorem same3_nothing_iff_obstructionFree (G : St) :
    Same3 G ⟨G.n, []⟩ ↔ RootGaugeNormalization.ObstructionFree G.n (excess G) := by
  rw [← RootGaugeNormalization.finite_obstruction_certificate_complete,
    RootGaugeNormalization.finite_zero_normal_iff_exact_gradient]
  have z : ∀ x y, excess ⟨G.n, []⟩ x y = 0 := fun _ _ => rfl
  constructor
  · rintro ⟨_, g, hg⟩
    refine ⟨g, fun x y hx hy => ?_⟩
    have := hg x y hx hy
    rw [z] at this
    omega
  · rintro ⟨g, hg⟩
    refine ⟨rfl, g, fun x y hx hy => ?_⟩
    rw [z, hg x y hx hy]
    omega

/-! ## The seed-23 cost -/

/-- `c` is the fewest changes from the empty state to a state of the result of `G`: some
sequence of `c` changes ends at a state of the result, and no sequence ending at a state of the
result has fewer. -/
def Cost3 (G : St) (c : Nat) : Prop :=
  (∃ H, Same3 H G ∧ Reach empty H c) ∧ ∀ H k, Same3 H G → Reach empty H k → c ≤ k

/-- A result has at most one cost. -/
theorem Cost3.unique {G : St} {c c' : Nat} (h : Cost3 G c) (h' : Cost3 G c') : c = c' :=
  Nat.le_antisymm (h'.1.elim fun H hH => h.2 H c' hH.1 hH.2)
    (h.1.elim fun H hH => h'.2 H c hH.1 hH.2)

/-- A cost of the result of `G` is a cost of the result of every state that is the same result
as `G`. -/
theorem Cost3.of_same3 {G G' : St} (h : Same3 G G') {c : Nat} (hc : Cost3 G c) : Cost3 G' c :=
  ⟨hc.1.elim fun H hH => ⟨H, hH.1.trans h, hH.2⟩, fun K k s r => hc.2 K k (s.trans h.symm) r⟩

/-- The cost belongs to the result, not to the state. -/
theorem Cost3.congr {G G' : St} (h : Same3 G G') {c : Nat} : Cost3 G c ↔ Cost3 G' c :=
  ⟨Cost3.of_same3 h, Cost3.of_same3 h.symm⟩

/-- Every well-formed state `H` of the result of `G` gives a state of that result reached from
the empty state by `phi H` additions: the plain state of `H`. -/
theorem reached_at_phi {G H : St} (hH : H.WF) (s : Same3 H G) :
    ∃ K, Same3 K G ∧ AddReach empty K (phi H) :=
  ⟨H.plainSt, (same3_of_same (same_plainSt H).symm).trans s, reach_plainSt hH⟩

/-- The cost of a result is at most `phi` of each of its well-formed states. -/
theorem Cost3.le_phi {G H : St} {c : Nat} (h : Cost3 G c) (hH : H.WF) (s : Same3 H G) :
    c ≤ phi H :=
  (reached_at_phi hH s).elim fun K hK => h.2 K (phi H) hK.1 hK.2.reach

/-- The cost of a result is the least seed-22 cost `phi` among its well-formed states. -/
theorem cost3_iff {G : St} {c : Nat} :
    Cost3 G c ↔
      (∃ H, H.WF ∧ Same3 H G ∧ phi H = c) ∧ ∀ H, H.WF → Same3 H G → c ≤ phi H := by
  constructor
  · intro h
    obtain ⟨H, s, r⟩ := h.1
    have hH := r.wf empty_wf
    exact ⟨⟨H, hH, s, Nat.le_antisymm (phi_le_of_reach_empty r) (h.le_phi hH s)⟩,
      fun K hK sK => h.le_phi hK sK⟩
  · rintro ⟨⟨H, hH, s, rfl⟩, lo⟩
    obtain ⟨K, sK, rK⟩ := reached_at_phi hH s
    exact ⟨⟨K, sK, rK.reach⟩, fun K' k s' r' =>
      Nat.le_trans (lo K' (r'.wf empty_wf) s') (phi_le_of_reach_empty r')⟩

/-! ### The shift sum -/

/-- Grid sums of tables that agree on the grid are equal. -/
theorem gridSum_congr {n : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ x y, x < n → y < n → f x y = g x y) : gridSum n f = gridSum n g :=
  rowSum_congr (fun x hx => rowSum_congr (fun y hy => h x y hx hy))

/-- The count of the table of `G` moved by `g`: `Σ_{x,y < n} |e(x, y) + g x − g y|`, over all
ordered pairs of present terms, loops included. -/
def shiftSum (G : St) (g : Nat → Int) : Nat :=
  gridSum G.n (fun x y => (excess G x y + (g x - g y)).natAbs)

/-- The shift sum reads `g` through its differences on the present terms only. -/
theorem shiftSum_of_diff (G : St) {g g' : Nat → Int}
    (h : ∀ x y, x < G.n → y < G.n → g x - g y = g' x - g' y) : shiftSum G g = shiftSum G g' :=
  gridSum_congr fun x y hx hy => by rw [h x y hx hy]

/-- A well-formed state with the term count of `G` whose table is the table of `G` moved by `g`
on the present terms has `phi` equal to `n` plus the shift sum of `G` at `g`. -/
theorem phi_eq_shift {G H : St} (hH : H.WF) (hn : H.n = G.n) (g : Nat → Int)
    (hg : ∀ x y, x < H.n → y < H.n → excess H x y = excess G x y + (g x - g y)) :
    phi H = G.n + shiftSum G g := by
  rw [phi_eq_excess hH, hn]
  exact congrArg (G.n + ·) (gridSum_congr fun x y hx hy =>
    congrArg Int.natAbs (hg x y (hn ▸ hx) (hn ▸ hy)))

/-- Every well-formed state of the result of `G` has `phi` equal to `n` plus a shift sum of `G`. -/
theorem phi_of_same3 {G H : St} (hH : H.WF) (s : Same3 H G) :
    ∃ g, phi H = G.n + shiftSum G g :=
  s.2.elim fun g hg => ⟨g, phi_eq_shift hH s.1 g hg⟩

/-- The table after raising every present term `x` `f x` times is the table before moved by
`f`. -/
theorem excess_raiseTo_shift (G : St) (f : Nat → Nat) :
    ∀ x y, x < (raiseTo G f G.n).n → y < (raiseTo G f G.n).n →
      excess (raiseTo G f G.n) x y = excess G x y + ((f x : Int) - (f y : Int)) :=
  fun x y hx hy =>
    (excess_raiseTo_all G f x y (raiseTo_n G f G.n ▸ hx) (raiseTo_n G f G.n ▸ hy)).trans
      (Int.add_sub_assoc _ _ _)

/-- Raising every present term `x` `f x` times stays in the result. -/
theorem same3_raiseTo (G : St) (f : Nat → Nat) : Same3 (raiseTo G f G.n) G :=
  ⟨raiseTo_n G f G.n, fun x => (f x : Int), excess_raiseTo_shift G f⟩

/-- `phi` after raising every present term `x` `f x` times. -/
theorem phi_raiseTo {G : St} (hG : G.WF) (f : Nat → Nat) :
    phi (raiseTo G f G.n) = G.n + shiftSum G (fun x => (f x : Int)) :=
  phi_eq_shift (raiseTo_wf f hG G.n (Nat.le_refl _)) (raiseTo_n G f G.n) _
    (excess_raiseTo_shift G f)

/-- Every shift sum of a well-formed `G` is `phi − n` of a well-formed state of its result:
raise each term `x` the number of times `g x` minus the least value of `g`. -/
theorem state_of_shift {G : St} (hG : G.WF) (g : Nat → Int) :
    ∃ H, H.WF ∧ Same3 H G ∧ phi H = G.n + shiftSum G g :=
  ⟨raiseTo G (lift g G.n) G.n, raiseTo_wf _ hG G.n (Nat.le_refl _), same3_raiseTo G _,
    (phi_raiseTo hG (lift g G.n)).trans (congrArg (G.n + ·)
      (shiftSum_of_diff G fun x y hx hy => by
        rw [lift_eq g hx, lift_eq g hy]
        omega))⟩

/-- Lower bound, every sequence: a sequence of `k` changes from the empty state ending at a
state of the result of `G` has `k ≥ n + Σ |e + g x − g y|` for the `g` that relates its end to
`G`. -/
theorem changes_ge_shift {G H : St} {k : Nat} (s : Same3 H G) (r : Reach empty H k) :
    ∃ g, G.n + shiftSum G g ≤ k :=
  (phi_of_same3 (r.wf empty_wf) s).elim fun g hg => ⟨g, hg ▸ phi_le_of_reach_empty r⟩

/-- Attainment, every `g`: for a well-formed `G` and every `g`, some state of the result of `G`
is reached from the empty state by `n + Σ |e + g x − g y|` additions. -/
theorem shift_attained {G : St} (hG : G.WF) (g : Nat → Int) :
    ∃ H, Same3 H G ∧ AddReach empty H (G.n + shiftSum G g) := by
  obtain ⟨H, hH, s, e⟩ := state_of_shift hG g
  exact e ▸ reached_at_phi hH s

/-- The seed-23 cost is the exact minimum `n + min_g Σ_{x,y<n} |e(x, y) + g x − g y|`.

Task: reach some state `H` of the result of a well-formed state `G` (`Same3 H G`) starting from
`empty`.
Comparison class: every finite sequence of `Step` changes (`Reach empty H k`), each change one of
the four kinds of `PairExcessCost.Step`.
Cost: the number of changes `k`.
The statement: `c` is that minimum exactly when `c` is a value `n + shiftSum G g` and a lower
bound of all such values, `g` ranging over all `Nat → Int`. It is put together from the lower
bound for every sequence (`changes_ge_shift`) and the attainment at every `g`
(`shift_attained`). -/
theorem cost3_iff_min {G : St} (hG : G.WF) {c : Nat} :
    Cost3 G c ↔ (∃ g, c = G.n + shiftSum G g) ∧ ∀ g, c ≤ G.n + shiftSum G g := by
  have below : Cost3 G c → ∀ g, c ≤ G.n + shiftSum G g := fun h g =>
    (shift_attained hG g).elim fun K hK => h.2 K _ hK.1 hK.2.reach
  constructor
  · intro h
    obtain ⟨H, s, r⟩ := h.1
    obtain ⟨g, hg⟩ := changes_ge_shift s r
    exact ⟨⟨g, Nat.le_antisymm (below h g) hg⟩, below h⟩
  · rintro ⟨⟨g, rfl⟩, least⟩
    obtain ⟨H, s, r⟩ := shift_attained hG g
    exact ⟨⟨H, s, r.reach⟩, fun K k sK rK =>
      (changes_ge_shift sK rK).elim fun g' hg' => Nat.le_trans (least g') hg'⟩

/-- The same minimum with the minimiser named: if `g` makes the shift sum of a well-formed `G`
least, then `n + shiftSum G g` changes reach the result of `G` and no sequence of changes
reaching it is shorter. -/
theorem cost3_of_minimiser {G : St} (hG : G.WF) {g : Nat → Int}
    (hmin : ∀ g', shiftSum G g ≤ shiftSum G g') :
    (∃ H, Same3 H G ∧ Reach empty H (G.n + shiftSum G g)) ∧
      ∀ H k, Same3 H G → Reach empty H k → G.n + shiftSum G g ≤ k :=
  (cost3_iff_min hG).2 ⟨⟨g, rfl⟩, fun g' => Nat.add_le_add_left (hmin g') _⟩

/-! ### The least shift sum exists -/

/-- Row sums are monotone. -/
theorem rowSum_le {n : Nat} {f g : Nat → Nat} (h : ∀ x, x < n → f x ≤ g x) :
    rowSum n f ≤ rowSum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (ih fun x hx => h x (Nat.lt_succ_of_lt hx)) (h k (Nat.lt_succ_self k))

/-- Grid sums are monotone. -/
theorem gridSum_le {n : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ x y, x < n → y < n → f x y ≤ g x y) : gridSum n f ≤ gridSum n g :=
  rowSum_le (fun x hx => rowSum_le (fun y hy => h x y hx hy))

/-- The grid sum of a sum of two tables is the sum of the grid sums. -/
theorem gridSum_add (n : Nat) (f g : Nat → Nat → Nat) :
    gridSum n (fun x y => f x y + g x y) = gridSum n f + gridSum n g := by
  unfold gridSum
  rw [← rowSum_add]
  exact rowSum_congr (fun x _ => rowSum_add n _ _)

/-- The shift sum reads `g` on the present terms only. -/
theorem shiftSum_congr (G : St) {g g' : Nat → Int} (h : ∀ x, x < G.n → g x = g' x) :
    shiftSum G g = shiftSum G g' :=
  shiftSum_of_diff G fun x y hx hy => by rw [h x hx, h y hy]

/-- `g` with every term of the set `S` moved up by one. -/
def bump (g : Nat → Int) (S : Nat → Bool) : Nat → Int :=
  fun x => g x + (if S x = true then 1 else 0)

/-- `h` with every term of the set `S` moved down by one. -/
def drop (h : Nat → Int) (S : Nat → Bool) : Nat → Int :=
  fun x => h x - (if S x = true then 1 else 0)

/-- All sets of terms among `0 … k − 1`, as Boolean tables that are `false` from `k` on. -/
def masks : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | k + 1 => masks k ++ (masks k).map (fun S x => decide (x = k) || S x)

/-- Every set of terms, cut to `0 … k − 1`, is listed in `masks k`. -/
theorem masks_complete (S : Nat → Bool) :
    ∀ k, ∃ S' ∈ masks k, ∀ x, S' x = (decide (x < k) && S x)
  | 0 => by
    refine ⟨fun _ => false, List.mem_cons_self, fun x => ?_⟩
    rw [decide_eq_false (Nat.not_lt_zero x), Bool.false_and]
  | k + 1 => by
    obtain ⟨S', hm, hS'⟩ := masks_complete S k
    cases hk : S k with
    | true =>
      refine ⟨fun x => decide (x = k) || S' x,
        List.mem_append_right _ (List.mem_map_of_mem hm), fun x => ?_⟩
      show (decide (x = k) || S' x) = (decide (x < k + 1) && S x)
      rw [hS' x]
      by_cases e : x = k
      · subst e
        rw [decide_eq_true rfl, decide_eq_true (show x < x + 1 by omega), hk]
        rfl
      · by_cases l : x < k
        · rw [decide_eq_false e, decide_eq_true l, decide_eq_true (show x < k + 1 by omega)]
          rfl
        · rw [decide_eq_false e, decide_eq_false l,
            decide_eq_false (show ¬ x < k + 1 by omega)]
          rfl
    | false =>
      refine ⟨S', List.mem_append_left _ hm, fun x => ?_⟩
      rw [hS' x]
      by_cases e : x = k
      · subst e
        rw [decide_eq_false (Nat.lt_irrefl x), decide_eq_true (show x < x + 1 by omega), hk]
        rfl
      · by_cases l : x < k
        · rw [decide_eq_true l, decide_eq_true (show x < k + 1 by omega)]
        · rw [decide_eq_false l, decide_eq_false (show ¬ x < k + 1 by omega)]

/-- Exchange: if `S` is the set of present terms where `h − g` takes its largest value `top`,
then moving `g` up on `S` and `h` down on `S` does not raise the sum of the two shift sums. -/
theorem shiftSum_exchange (G : St) (g h : Nat → Int) (top : Int) (S : Nat → Bool)
    (hS : ∀ x, x < G.n → (S x = true ↔ h x - g x = top))
    (hle : ∀ x, x < G.n → h x - g x ≤ top) :
    shiftSum G (bump g S) + shiftSum G (drop h S) ≤ shiftSum G g + shiftSum G h := by
  unfold shiftSum
  rw [← gridSum_add, ← gridSum_add]
  refine gridSum_le (fun x y hx hy => ?_)
  have bx := hle x hx
  have b_y := hle y hy
  simp only [bump, drop]
  by_cases cx : h x - g x = top
  · by_cases cy : h y - g y = top
    · rw [if_pos ((hS x hx).2 cx), if_pos ((hS y hy).2 cy)]
      omega
    · rw [if_pos ((hS x hx).2 cx), if_neg (fun e => cy ((hS y hy).1 e))]
      omega
  · by_cases cy : h y - g y = top
    · rw [if_neg (fun e => cx ((hS x hx).1 e)), if_pos ((hS y hy).2 cy)]
      omega
    · rw [if_neg (fun e => cx ((hS x hx).1 e)), if_neg (fun e => cy ((hS y hy).1 e))]
      omega

/-- Induction behind `local_min_global`: if `h − g` stays within `L … L + k` on the present terms
and no set of terms moved up lowers the shift sum at `g`, then `g` is no worse than `h`. -/
theorem local_min_global_aux (G : St) (g : Nat → Int)
    (hloc : ∀ S ∈ masks G.n, shiftSum G g ≤ shiftSum G (bump g S)) (L : Int) :
    ∀ (k : Nat) (h : Nat → Int),
      (∀ x, x < G.n → L ≤ h x - g x ∧ h x - g x ≤ L + k) → shiftSum G g ≤ shiftSum G h
  | 0, h, hb =>
    Nat.le_of_eq (shiftSum_of_diff G fun x y hx hy => by
      have a := hb x hx
      have b := hb y hy
      omega)
  | k + 1, h, hb => by
    let S : Nat → Bool := fun x => decide (h x - g x = L + (k + 1 : Nat))
    have hS : ∀ x, x < G.n → (S x = true ↔ h x - g x = L + (k + 1 : Nat)) :=
      fun x _ => decide_eq_true_iff
    obtain ⟨S', hm, hS'⟩ := masks_complete S G.n
    have e1 : shiftSum G (bump g S) = shiftSum G (bump g S') := by
      refine shiftSum_congr G (fun x hx => ?_)
      show g x + (if S x = true then 1 else 0) = g x + (if S' x = true then 1 else 0)
      rw [hS' x, decide_eq_true hx, Bool.true_and]
    have ex := shiftSum_exchange G g h (L + (k + 1 : Nat)) S hS (fun x hx => (hb x hx).2)
    have lo := hloc S' hm
    have ih := local_min_global_aux G g hloc L k (drop h S) (fun x hx => by
      have a := hb x hx
      show L ≤ h x - (if S x = true then 1 else 0) - g x ∧
        h x - (if S x = true then 1 else 0) - g x ≤ L + k
      by_cases c : h x - g x = L + (k + 1 : Nat)
      · rw [if_pos ((hS x hx).2 c)]
        exact ⟨by omega, by omega⟩
      · rw [if_neg (fun e => c ((hS x hx).1 e))]
        exact ⟨by omega, by omega⟩)
    omega

/-- If moving `g` up by one on no set of present terms lowers the shift sum, then `g` makes the
shift sum least among all `h : Nat → Int`. -/
theorem local_min_global (G : St) (g : Nat → Int)
    (hloc : ∀ S ∈ masks G.n, shiftSum G g ≤ shiftSum G (bump g S)) (h : Nat → Int) :
    shiftSum G g ≤ shiftSum G h := by
  let d : Nat → Int := fun x => h x - g x
  let L : Int := lowBound d G.n
  let U : Int := - lowBound (fun x => - d x) G.n
  refine local_min_global_aux G g hloc L (U - L).toNat h (fun x hx => ?_)
  have a : L ≤ d x := lowBound_le d G.n x hx
  have b : lowBound (fun x => - d x) G.n ≤ - d x := lowBound_le (fun x => - d x) G.n x hx
  have a' : L ≤ h x - g x := a
  have b' : h x - g x ≤ U := by
    show h x - g x ≤ - lowBound (fun x => - d x) G.n
    have : d x = h x - g x := rfl
    omega
  refine ⟨a', ?_⟩
  omega

/-- Some `g` makes the shift sum least. -/
theorem shiftSum_minimiser_exists (G : St) : ∃ g, ∀ h, shiftSum G g ≤ shiftSum G h := by
  have aux : ∀ (m : Nat) (g : Nat → Int), shiftSum G g ≤ m →
      ∃ g₀, ∀ h, shiftSum G g₀ ≤ shiftSum G h := by
    intro m
    induction m with
    | zero =>
      intro g hm
      exact ⟨g, fun h => by omega⟩
    | succ m ih =>
      intro g hm
      by_cases hd : ∃ S, S ∈ masks G.n ∧ shiftSum G (bump g S) < shiftSum G g
      · obtain ⟨S, _, hlt⟩ := hd
        exact ih (bump g S) (by omega)
      · exact ⟨g, local_min_global G g (fun S hS =>
          Nat.le_of_not_lt (fun hlt => hd ⟨S, hS, hlt⟩))⟩
  exact aux (shiftSum G (fun _ => 0)) (fun _ => 0) (Nat.le_refl _)

/-- Every well-formed state has a cost: for some `g` that makes the shift sum least,
`n + shiftSum G g` is the fewest changes from the empty state to the result of `G`. -/
theorem cost3_exists {G : St} (hG : G.WF) :
    ∃ g, (∀ h, shiftSum G g ≤ shiftSum G h) ∧ Cost3 G (G.n + shiftSum G g) :=
  (shiftSum_minimiser_exists G).elim fun g hg => ⟨g, hg, cost3_of_minimiser hG hg⟩

/-! ### Two terms, three terms -/

/-- The grid sum over two terms, written out. -/
theorem gridSum_two (f : Nat → Nat → Nat) :
    gridSum 2 f = f 0 0 + f 0 1 + (f 1 0 + f 1 1) := by
  simp only [gridSum, rowSum]
  omega

/-- The grid sum over three terms, written out. -/
theorem gridSum_three (f : Nat → Nat → Nat) :
    gridSum 3 f =
      f 0 0 + f 0 1 + f 0 2 + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
  simp only [gridSum, rowSum]
  omega

/-- The shift sum on two terms, written out: the two loops, which no `g` moves, and the two
cells between the terms, moved by `d = g 0 − g 1` and by `−d`. -/
theorem shiftSum_two {G : St} (hn : G.n = 2) (g : Nat → Int) :
    shiftSum G g = (excess G 0 0).natAbs + (excess G 1 1).natAbs +
      ((excess G 0 1 + (g 0 - g 1)).natAbs + (excess G 1 0 - (g 0 - g 1)).natAbs) := by
  have l0 : excess G 0 0 + (g 0 - g 0) = excess G 0 0 := by omega
  have l1 : excess G 1 1 + (g 1 - g 1) = excess G 1 1 := by omega
  have back : excess G 1 0 + (g 1 - g 0) = excess G 1 0 - (g 0 - g 1) := by omega
  unfold shiftSum
  rw [hn, gridSum_two, l0, l1, back]
  omega

/-- On two terms the shift sum is least where term `0` is moved by `− e(0, 1)`, and the least
value is `|e(0,0)| + |e(1,1)| + |e(0,1) + e(1,0)|`. -/
theorem shiftSum_two_least {G : St} (hn : G.n = 2) :
    shiftSum G (fun x => if x = 0 then - excess G 0 1 else 0) =
        (excess G 0 0).natAbs + (excess G 1 1).natAbs +
          (excess G 0 1 + excess G 1 0).natAbs ∧
      ∀ g, (excess G 0 0).natAbs + (excess G 1 1).natAbs +
        (excess G 0 1 + excess G 1 0).natAbs ≤ shiftSum G g := by
  constructor
  · rw [shiftSum_two hn, if_pos rfl, if_neg (by decide : ¬ (1 : Nat) = 0)]
    omega
  · intro g
    rw [shiftSum_two hn]
    omega

/-- With two terms the cost is `2 + |e(0,0)| + |e(1,1)| + |e(0,1) + e(1,0)|`. -/
theorem cost3_two {G : St} (hG : G.WF) (hn : G.n = 2) :
    Cost3 G (2 + (excess G 0 0).natAbs + (excess G 1 1).natAbs +
      (excess G 0 1 + excess G 1 0).natAbs) := by
  have least := shiftSum_two_least hn
  have h := cost3_of_minimiser hG (g := fun x => if x = 0 then - excess G 0 1 else 0)
    (fun g' => least.1 ▸ least.2 g')
  rw [least.1, hn, ← Nat.add_assoc, ← Nat.add_assoc] at h
  exact h

/-- With three terms, `phi` of a well-formed state is at least 3 plus the absolute sums around
the three terms, both ways round. -/
theorem phi_ge_around {H : St} (hH : H.WF) (hn : H.n = 3) :
    3 + (excess H 0 1 + excess H 1 2 + excess H 2 0).natAbs +
        (excess H 0 2 + excess H 2 1 + excess H 1 0).natAbs ≤ phi H := by
  rw [phi_eq_excess hH, hn, gridSum_three]
  have u : (excess H 0 1 + excess H 1 2 + excess H 2 0).natAbs ≤
      (excess H 0 1).natAbs + (excess H 1 2).natAbs + (excess H 2 0).natAbs := by omega
  have v : (excess H 0 2 + excess H 2 1 + excess H 1 0).natAbs ≤
      (excess H 0 2).natAbs + (excess H 2 1).natAbs + (excess H 1 0).natAbs := by omega
  generalize (excess H 0 1 + excess H 1 2 + excess H 2 0).natAbs = p at u ⊢
  generalize (excess H 0 2 + excess H 2 1 + excess H 1 0).natAbs = q at v ⊢
  omega

/-- Three terms, every sequence. Task: from the empty state reach a state `H` of the result of
a three-term `G`; comparison class: every finite sequence of changes; cost: its length `k`.
Then `k` is at least 3 plus the absolute sums around the three terms of `G`, both ways round. -/
theorem reach_three_ge {G H : St} (hn : G.n = 3) {k : Nat} (s : Same3 H G)
    (r : Reach empty H k) : 3 + (excess G 0 1 + excess G 1 2 + excess G 2 0).natAbs +
      (excess G 0 2 + excess G 2 1 + excess G 1 0).natAbs ≤ k := by
  have h3 : H.n = 3 := s.1.trans hn
  rw [← s.around (x := 0) (y := 1) (z := 2) (by omega) (by omega) (by omega),
    ← s.around (x := 0) (y := 2) (z := 1) (by omega) (by omega) (by omega)]
  exact Nat.le_trans (phi_ge_around (r.wf empty_wf) h3) (phi_le_of_reach_empty r)

/-- With three terms the cost is at least 3 plus the absolute sums around the three terms, both
ways round. -/
theorem cost3_three_ge {G : St} (hn : G.n = 3) {c : Nat} (h : Cost3 G c) :
    3 + (excess G 0 1 + excess G 1 2 + excess G 2 0).natAbs +
        (excess G 0 2 + excess G 2 1 + excess G 1 0).natAbs ≤ c :=
  h.1.elim fun _ hH => reach_three_ge hn hH.1 hH.2

/-- A well-formed three-term state whose `phi` meets the bound of `reach_three_ge` has `phi`
as the cost of its result. -/
theorem cost3_three_of_meets {G : St} (hG : G.WF) (hn : G.n = 3)
    (e : phi G = 3 + (excess G 0 1 + excess G 1 2 + excess G 2 0).natAbs +
      (excess G 0 2 + excess G 2 1 + excess G 1 0).natAbs) : Cost3 G (phi G) :=
  ⟨(reached_at_phi hG (Same3.refl G)).elim fun K hK => ⟨K, hK.1, hK.2.reach⟩,
    fun _ _ s r => e ▸ reach_three_ge hn s r⟩

/-- Well-formedness read off a Boolean check of the atom list. -/
theorem wf_of_check {G : St}
    (h : G.A.all (fun a => decide (a.x < G.n ∧ a.y < G.n)) = true) : G.WF :=
  fun a ha => of_decide_eq_true (List.all_eq_true.1 h a ha)

/-- Three terms `a b c` with `arb`, `brc`, `cra` twice each and `bsa`, `csb`, `asc` once. -/
def triTwelve : St :=
  ⟨3, [⟨.r, 0, 1⟩, ⟨.r, 0, 1⟩, ⟨.r, 1, 2⟩, ⟨.r, 1, 2⟩, ⟨.r, 2, 0⟩, ⟨.r, 2, 0⟩,
    ⟨.s, 1, 0⟩, ⟨.s, 2, 1⟩, ⟨.s, 0, 2⟩]⟩

/-- Three terms `a b c` with `arb`, `brc`, `cra` once each. -/
def triSix : St := ⟨3, [⟨.r, 0, 1⟩, ⟨.r, 1, 2⟩, ⟨.r, 2, 0⟩]⟩

/-- `triTwelve` is well formed. -/
theorem triTwelve_wf : triTwelve.WF := wf_of_check (by decide)

/-- `triSix` is well formed. -/
theorem triSix_wf : triSix.WF := wf_of_check (by decide)

/-- Loops and two-way sums do not fix the cost: `triTwelve` and `triSix` have the same loops
(zero) and the same two-way sums (one at each pair of different terms), and cost 12 and 6. -/
theorem loops_and_two_way_do_not_fix_the_cost :
    (∀ x, x < 3 → excess triTwelve x x = excess triSix x x) ∧
    (∀ x y, x < 3 → y < 3 →
      excess triTwelve x y + excess triTwelve y x = excess triSix x y + excess triSix y x) ∧
    Cost3 triTwelve 12 ∧ Cost3 triSix 6 := by
  have two : ∀ x, x < 3 → ∀ y, y < 3 →
      excess triTwelve x y + excess triTwelve y x = excess triSix x y + excess triSix y x := by
    decide
  have twelve : phi triTwelve = 12 := by decide
  have six : phi triSix = 6 := by decide
  exact ⟨by decide, fun x y hx hy => two x hx y hy,
    twelve ▸ cost3_three_of_meets triTwelve_wf rfl (by decide),
    six ▸ cost3_three_of_meets triSix_wf rfl (by decide)⟩

/-! ## Parity, and how far one change moves the cost -/

/-- The seed-22 generated sameness keeps the parity of the size. -/
theorem gen_size_parity {G H : St} (h : Gen G H) : G.size % 2 = H.size % 2 :=
  Gen.closure_le (R := fun G H => G.size % 2 = H.size % 2) Eq.symm Eq.trans
    (fun {G H} hn hp => by
      show (G.n + G.A.length) % 2 = (H.n + H.A.length) % 2
      rw [hn, hp.length_eq])
    (fun G x y _ _ => by
      show (G.n + G.A.length) % 2 = (G.n + (G.A.length + 1 + 1)) % 2
      omega) h

/-- The seed-23 generated sameness keeps the parity of the size. -/
theorem Gen3.size_parity {G H : St} (h : Gen3 G H) : G.size % 2 = H.size % 2 :=
  Gen3.closure_le (R := fun G H => G.size % 2 = H.size % 2) Eq.symm Eq.trans gen_size_parity
    (fun G x hx => by
      show G.size % 2 = (GaugeCostDistance.raise G x).size % 2
      rw [raise_size G x hx]
      omega) h

/-- The parity of the size (terms plus atoms) belongs to the result. -/
theorem Same3.size_parity {G H : St} (hG : G.WF) (hH : H.WF) (h : Same3 G H) :
    G.size % 2 = H.size % 2 :=
  Gen3.size_parity ((gen3_iff_same3 hG hH).2 h)

/-- No single change returns a well-formed state to its own result. -/
theorem step_not_same3 {G H : St} (st : Step G H) (hG : G.WF) : ¬ Same3 G H := fun h => by
  have kept := h.size_parity hG (st.wf hG)
  have moved := reach_size_parity (Reach.single st)
  omega

/-- A sequence of `k` changes from the empty state to a state of the result of a well-formed
`G` has `k` of the parity of the size of `G`. -/
theorem reach_parity_same3 {G H : St} {k : Nat} (hG : G.WF) (s : Same3 H G)
    (r : Reach empty H k) : k % 2 = G.size % 2 := by
  have moved := reach_size_parity r
  have kept := s.size_parity (r.wf empty_wf) hG
  have start : empty.size = 0 := rfl
  omega

/-- The cost of a result has the parity of the size of each of its well-formed states. -/
theorem Cost3.parity {G : St} (hG : G.WF) {c : Nat} (h : Cost3 G c) : c % 2 = G.size % 2 :=
  h.1.elim fun _ hH => reach_parity_same3 hG hH.1 hH.2

/-- Every change moves the cost of the result by an odd amount. -/
theorem step_cost3_odd {G H : St} (st : Step G H) (hG : G.WF) {c c' : Nat} (h : Cost3 G c)
    (h' : Cost3 H c') : (c + c') % 2 = 1 := by
  have moved := reach_size_parity (Reach.single st)
  have before := h.parity hG
  have after := h'.parity (st.wf hG)
  omega

/-- One change of a well-formed state `G` ends in a result of cost at most `phi G + 1`. -/
theorem step_cost3_le {G H : St} (st : Step G H) (hG : G.WF) {c' : Nat} (h' : Cost3 H c') :
    c' ≤ phi G + 1 := by
  exact Nat.le_trans (h'.le_phi (st.wf hG) (Same3.refl H)) st.phi_le

/-! ### Adding a term to a state that does not assert the fewest -/

/-- A state asserting nothing is well formed. -/
theorem nothing_wf (n : Nat) : St.WF ⟨n, []⟩ := fun _ h => (List.not_mem_nil h).elim

/-- Raising a term several times stays in the result. The term need not be present: raising an
absent term changes no cell among the present terms. -/
theorem same3_raiseN (G : St) (x : Nat) : ∀ m : Nat, Same3 G (raiseN G x m)
  | 0 => Same3.refl G
  | m + 1 => (same3_raiseN G x m).trans (same3_raise _ x)

/-- Two terms with term `0` raised `k` times: `0 r 1` and `1 s 0` asserted `k` times each. -/
def pairK (k : Nat) : St := raiseN ⟨2, []⟩ 0 k

/-- `pairK k` is well formed. -/
theorem pairK_wf (k : Nat) : (pairK k).WF :=
  raiseN_wf (G := ⟨2, []⟩) (x := 0) Nat.zero_lt_two (nothing_wf 2) k

/-- `pairK k` is a state of the result asserting nothing on two terms. -/
theorem pairK_nothing (k : Nat) : Same3 (pairK k) ⟨2, []⟩ :=
  (same3_raiseN ⟨2, []⟩ 0 k).symm

/-- The table of `pairK k`: `k` at `(0, 1)`, `−k` at `(1, 0)`, zero elsewhere. -/
theorem excess_pairK (k u v : Nat) :
    excess (pairK k) u v =
      (if u = 0 then (if v = 1 then (k : Int) else 0) else 0) -
        (if u = 1 then (if v = 0 then (k : Int) else 0) else 0) := by
  have terms : (pairK k).n ≤ 2 := Nat.le_of_eq (raiseN_n ⟨2, []⟩ 0 k)
  have outside : (pairK k).n ≤ u ∨ (pairK k).n ≤ v → excess (pairK k) u v = 0 :=
    excess_out (pairK_wf k)
  rcases Nat.lt_or_ge u 2 with hu | hu
  · rcases Nat.lt_or_ge v 2 with hv | hv
    · have h := excess_raiseN ⟨2, []⟩ 0 k u v hu hv
      have none : excess ⟨2, []⟩ u v = 0 := rfl
      rw [none] at h
      refine h.trans ?_
      repeat' split
      all_goals omega
    · rw [outside (Or.inr (Nat.le_trans terms hv))]
      repeat' split
      all_goals omega
  · rw [outside (Or.inl (Nat.le_trans terms hu))]
    repeat' split
    all_goals omega

/-- Adding a term can raise the cost by `2k + 1` for every `k`: `pairK k` is a state of the
result asserting nothing on two terms (cost 2), and one change, adding a term, ends in a result
of cost `3 + 2k`. -/
theorem adding_a_term_raises_the_cost (k : Nat) :
    Step (pairK k) (pairK k).addTerm ∧ Cost3 (pairK k) 2 ∧
      Cost3 (pairK k).addTerm (3 + 2 * k) := by
  have st : Step (pairK k) (pairK k).addTerm := Step.addTerm _
  have hw : (pairK k).addTerm.WF := st.wf (pairK_wf k)
  have hn : (pairK k).addTerm.n = 3 := congrArg (· + 1) (raiseN_n ⟨2, []⟩ 0 k)
  have e : ∀ u v, excess (pairK k).addTerm u v =
      (if u = 0 then (if v = 1 then (k : Int) else 0) else 0) -
        (if u = 1 then (if v = 0 then (k : Int) else 0) else 0) := excess_pairK k
  have e01 : excess (pairK k).addTerm 0 1 = k := (e 0 1).trans (Int.sub_zero _)
  have e10 : excess (pairK k).addTerm 1 0 = -k := (e 1 0).trans (Int.zero_sub _)
  have e00 : excess (pairK k).addTerm 0 0 = 0 := (e 0 0).trans (Int.sub_zero _)
  have e02 : excess (pairK k).addTerm 0 2 = 0 := (e 0 2).trans (Int.sub_zero _)
  have e11 : excess (pairK k).addTerm 1 1 = 0 := (e 1 1).trans (Int.sub_zero _)
  have e12 : excess (pairK k).addTerm 1 2 = 0 := (e 1 2).trans (Int.sub_zero _)
  have e20 : excess (pairK k).addTerm 2 0 = 0 := (e 2 0).trans (Int.sub_zero _)
  have e21 : excess (pairK k).addTerm 2 1 = 0 := (e 2 1).trans (Int.sub_zero _)
  have e22 : excess (pairK k).addTerm 2 2 = 0 := (e 2 2).trans (Int.sub_zero _)
  have value : phi (pairK k).addTerm = 3 + 2 * k := by
    rw [phi_eq_excess hw, hn, gridSum_three, e00, e01, e02, e10, e11, e12, e20, e21, e22]
    omega
  have meets : Cost3 (pairK k).addTerm (phi (pairK k).addTerm) :=
    cost3_three_of_meets hw hn (by
      rw [value, e01, e12, e20, e02, e21, e10]
      omega)
  exact ⟨st, (Cost3.congr (pairK_nothing k)).2 (cost3_two (nothing_wf 2) rfl), value ▸ meets⟩

/-! ## States asserting the fewest -/

/-- `G` asserts the fewest among the well-formed states of its result. -/
def Fewest (G : St) : Prop := G.WF ∧ ∀ H, H.WF → Same3 H G → G.A.length ≤ H.A.length

/-- A state asserting the fewest asserts no pair in both relations. -/
theorem Fewest.plain {G : St} (h : Fewest G) : together G.A = [] :=
  List.eq_nil_of_length_eq_zero (by
    have short : G.A.length ≤ (PairExcessCost.plain G.A).length :=
      h.2 G.plainSt (plainSt_wf h.1) (same3_of_same (same_plainSt G).symm)
    have parts := length_split G.A
    omega)

/-- A state asserting no pair in both relations has `phi` equal to its size. -/
theorem phi_eq_size_of_plain {G : St} (ht : together G.A = []) : phi G = G.size := by
  have parts := size_eq_phi_add_together G
  rw [ht, List.length_nil, Nat.add_zero] at parts
  exact parts.symm

/-- The size of a state asserting the fewest is at most `phi` of every well-formed state of its
result. -/
theorem Fewest.size_le_phi {G H : St} (h : Fewest G) (hH : H.WF) (s : Same3 H G) :
    G.size ≤ phi H := by
  have short : G.A.length ≤ (PairExcessCost.plain H.A).length :=
    h.2 H.plainSt (plainSt_wf hH) ((same3_of_same (same_plainSt H).symm).trans s)
  have terms : H.n = G.n := s.1
  show G.n + G.A.length ≤ H.n + (PairExcessCost.plain H.A).length
  omega

/-- A well-formed state asserts the fewest exactly when it asserts no pair in both relations
and its `phi` is the cost of its result. -/
theorem fewest_iff {G : St} (hG : G.WF) :
    Fewest G ↔ together G.A = [] ∧ Cost3 G (phi G) := by
  constructor
  · intro h
    obtain ⟨K, sK, rK⟩ := reached_at_phi hG (Same3.refl G)
    exact ⟨h.plain, ⟨K, sK, rK.reach⟩, fun H k s r =>
      Nat.le_trans (Nat.le_trans (phi_le_size G) (h.size_le_phi (r.wf empty_wf) s))
        (phi_le_of_reach_empty r)⟩
  · intro h
    refine ⟨hG, fun H hH s => ?_⟩
    have low : phi G ≤ phi H := h.2.le_phi hH s
    have full : phi G = G.size := phi_eq_size_of_plain h.1
    have top : phi H ≤ H.size := phi_le_size H
    have terms : H.n = G.n := s.1
    have sizeG : G.size = G.n + G.A.length := rfl
    have sizeH : H.size = H.n + H.A.length := rfl
    omega

/-- From a well-formed state whose `phi` is the cost of its result, one change raises the cost
of the result by at most one. The state may assert pairs in both relations. -/
theorem phi_cost_step_le {G H : St} (st : Step G H) (hG : G.WF) (h0 : Cost3 G (phi G))
    {c c' : Nat} (h : Cost3 G c) (h' : Cost3 H c') : c' ≤ c + 1 :=
  Cost3.unique h0 h ▸ step_cost3_le st hG h'

/-- From a state asserting the fewest, one change raises the cost of the result by at most
one. `Fewest G` enters only through `G.WF` and `Cost3 G (phi G)`; the part of `Fewest G` that
says no pair is asserted in both relations is not used. `phi_cost_step_le` is the statement
under the two hypotheses that are used, and this one is its corollary. -/
theorem fewest_step_cost_le {G H : St} (st : Step G H) (hF : Fewest G) {c c' : Nat}
    (h : Cost3 G c) (h' : Cost3 H c') : c' ≤ c + 1 := by
  exact phi_cost_step_le st hF.1 ((fewest_iff hF.1).1 hF).2 h h'

/-- The absolute value of a sum of two integers is the sum of their absolute values exactly
when neither is negative or neither is positive. -/
theorem natAbs_add_eq_iff (a b : Int) :
    (a + b).natAbs = a.natAbs + b.natAbs ↔ (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  constructor
  · intro e
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · intro h
    rcases h with h | h
    · omega
    · omega

/-- Two terms: a well-formed state asserting no pair in both relations asserts the fewest
exactly when its two excesses between the two terms do not have opposite signs. -/
theorem fewest_two_iff {G : St} (hG : G.WF) (hn : G.n = 2) (ht : together G.A = []) :
    Fewest G ↔
      (0 ≤ excess G 0 1 ∧ 0 ≤ excess G 1 0) ∨ (excess G 0 1 ≤ 0 ∧ excess G 1 0 ≤ 0) := by
  have spread : phi G = 2 + (excess G 0 0).natAbs + (excess G 1 1).natAbs +
      ((excess G 0 1).natAbs + (excess G 1 0).natAbs) := by
    rw [phi_eq_excess hG, hn, gridSum_two]
    omega
  rw [← natAbs_add_eq_iff, fewest_iff hG]
  constructor
  · intro h
    have least := Cost3.unique h.2 (cost3_two hG hn)
    omega
  · intro e
    have meets : phi G = 2 + (excess G 0 0).natAbs + (excess G 1 1).natAbs +
        (excess G 0 1 + excess G 1 0).natAbs := by omega
    exact ⟨ht, meets ▸ cost3_two hG hn⟩

/-- `phi` of a well-formed state is `n` plus its shift sum at the constant zero. -/
theorem phi_eq_shift_zero {G : St} (hG : G.WF) : phi G = G.n + shiftSum G (fun _ => 0) :=
  phi_eq_shift hG rfl _ fun x y _ _ => by
    show excess G x y = excess G x y + ((0 : Int) - 0)
    omega

/-- `phi` after raising the terms of a set once: the shift by one on the set. -/
theorem phi_raise_set {G : St} (hG : G.WF) (S : Nat → Bool) :
    phi (raiseTo G (fun x => if S x = true then 1 else 0) G.n) =
      G.n + shiftSum G (bump (fun _ => 0) S) := by
  rw [phi_raiseTo hG]
  refine congrArg (G.n + ·) (shiftSum_congr G fun x _ => ?_)
  show ((if S x = true then 1 else 0 : Nat) : Int) = 0 + (if S x = true then 1 else 0)
  cases S x <;> rfl

/-- The fewest criterion by sets of terms: a well-formed state asserts the fewest exactly when
it asserts no pair in both relations and raising no set of its terms once lowers its `phi`. -/
theorem fewest_iff_no_set_lowers {G : St} (hG : G.WF) :
    Fewest G ↔ together G.A = [] ∧
      ∀ S : Nat → Bool, phi G ≤ phi (raiseTo G (fun x => if S x = true then 1 else 0) G.n) := by
  rw [fewest_iff hG]
  refine and_congr_right fun _ => ⟨fun hc S => ?_, fun hS => ?_⟩
  · exact hc.le_phi (raiseTo_wf _ hG G.n (Nat.le_refl _)) (same3_raiseTo G _)
  · rw [phi_eq_shift_zero hG]
    refine cost3_of_minimiser hG (local_min_global G _ fun S _ => ?_)
    have a := hS S
    rw [phi_raise_set hG, phi_eq_shift_zero hG] at a
    omega

/-- Four terms `a b c d` with `crd`, `asb`, `asc`, `dsb`, `dsc`. -/
def fourWitness : St :=
  ⟨4, [⟨.r, 2, 3⟩, ⟨.s, 0, 1⟩, ⟨.s, 0, 2⟩, ⟨.s, 3, 1⟩, ⟨.s, 3, 2⟩]⟩

/-- Every term but `x` raised once (on the excess: `x` lowered once). -/
def raiseAllBut (G : St) (x : Nat) : St := raiseTo G (fun y => if y = x then 0 else 1) G.n

/-- `fourWitness` is well formed. -/
theorem fourWitness_wf : fourWitness.WF := wf_of_check (by decide)

/-- Four terms: single terms do not find the fewest. `fourWitness` asserts no pair in both
relations; raising one term once, or every term but one once, never lowers its `phi` (five
assertions); raising terms `0` and `3` lowers it by two; so, by the criterion by sets of terms
with the set `{0, 3}`, it does not assert the fewest. -/
theorem four_single_terms_do_not_find_the_fewest :
    together fourWitness.A = [] ∧
    (∀ x, x < 4 → phi fourWitness ≤ phi (raise fourWitness x)) ∧
    (∀ x, x < 4 → phi fourWitness ≤ phi (raiseAllBut fourWitness x)) ∧
    phi (raise (raise fourWitness 0) 3) + 2 = phi fourWitness ∧
    ¬ Fewest fourWitness := by
  refine ⟨by decide, by decide, by decide, by decide, fun h => ?_⟩
  have low := ((fewest_iff_no_set_lowers fourWitness_wf).1 h).2 (fun x => x == 0 || x == 3)
  exact absurd low (by decide)

/-! ## Rewriting the terms: the cost in every writing -/

/-- Rewritings compose. -/
theorem IsRw.comp {n : Nat} {f g f' g' : Nat → Nat} (h : IsRw n f g) (h' : IsRw n f' g') :
    IsRw n (f' ∘ f) (g ∘ g') :=
  { f_lt := fun x hx => h'.f_lt (f x) (h.f_lt x hx)
    g_lt := fun x hx => h.g_lt (g' x) (h'.g_lt x hx)
    gf := fun x hx => (congrArg g (h'.gf (f x) (h.f_lt x hx))).trans (h.gf x hx)
    fg := fun x hx => (congrArg f' (h.fg (g' x) (h'.g_lt x hx))).trans (h'.fg x hx) }

/-- Rewriting twice is rewriting by the composite. -/
theorem rename_comp (G : St) (f f' : Nat → Nat) :
    rename (rename G f) f' = rename G (f' ∘ f) :=
  congrArg (St.mk G.n) (List.map_map ..)

/-- A rewriting carries the seed-23 sameness along. -/
theorem same3_rename {G H : St} {f g : Nat → Nat} (s : Same3 G H) (h : IsRw G.n f g)
    (hG : G.WF) (hH : H.WF) : Same3 (rename G f) (rename H f) := by
  obtain ⟨hn, w, hw⟩ := s
  have hr : IsRw H.n f g := hn ▸ h
  refine ⟨hn, fun u => w (g u), fun u v hu hv => ?_⟩
  have iu : u < G.n := hu
  have iv : v < G.n := hv
  rw [excess_rename_inv h hG iu iv, excess_rename_inv hr hH (hn ▸ iu) (hn ▸ iv)]
  exact hw (g u) (g v) (h.g_lt u iu) (h.g_lt v iv)

/-- Rewriting back: if `G` rewritten by `f` is the result of `H`, then `H` rewritten by the
inverse of `f` is the result of `G`. -/
theorem same3_rename_back {G H : St} {f g : Nat → Nat} (hr : IsRw G.n f g) (hG : G.WF)
    (hH : H.WF) (s : Same3 (rename G f) H) : Same3 (rename H g) G := by
  have back : Same3 (rename (rename G f) g) (rename H g) :=
    same3_rename s hr.symm (rename_wf hr hG) hH
  rw [rename_rename hr hG] at back
  exact back.symm

/-- Seed-23 sameness, writing included: some rewriting of `G` is the same result as `H`. -/
def SameW3 (G H : St) : Prop := ∃ f g, IsRw G.n f g ∧ Same3 (rename G f) H

/-- Sameness at a fixed writing is sameness with rewriting allowed. -/
theorem Same3.sameW3 {G H : St} (h : Same3 G H) : SameW3 G H :=
  ⟨id, id, IsRw.id G.n, (rename_id G).symm ▸ h⟩

/-- On well-formed states `SameW3` is symmetric. -/
theorem SameW3.symm {G H : St} (h : SameW3 G H) (hG : G.WF) (hH : H.WF) : SameW3 H G := by
  obtain ⟨f, g, hr, s⟩ := h
  have terms : G.n = H.n := s.1
  exact ⟨g, f, terms ▸ hr.symm, same3_rename_back hr hG hH s⟩

/-- On well-formed states `SameW3` is transitive. -/
theorem SameW3.trans {G H K : St} (h1 : SameW3 G H) (h2 : SameW3 H K) (hG : G.WF)
    (hH : H.WF) : SameW3 G K := by
  obtain ⟨f, g, hr, s⟩ := h1
  obtain ⟨f', g', hr', s'⟩ := h2
  have terms : G.n = H.n := s.1
  have hr2 : IsRw G.n f' g' := terms ▸ hr'
  refine ⟨f' ∘ f, g ∘ g', hr.comp hr2, ?_⟩
  rw [← rename_comp]
  exact (same3_rename s hr2 (rename_wf hr hG) hH).trans s'

/-- The sameness the seed-23 clauses generate, rewriting of the terms included: `Gen3`, or a
well-formed state with its terms rewritten, closed under symmetry and transitivity. -/
inductive GenW3 : St → St → Prop
  | gen {G H : St} : Gen3 G H → GenW3 G H
  | writing (G : St) (f g : Nat → Nat) (h : IsRw G.n f g) (hw : G.WF) : GenW3 G (rename G f)
  | symm {G H : St} : GenW3 G H → GenW3 H G
  | trans {G H K : St} : GenW3 G H → GenW3 H K → GenW3 G K

/-- `GenW3` is the least symmetric and transitive relation that holds on `Gen3` and between a
well-formed state and each of its rewritings: every relation with these four properties
contains it. -/
theorem GenW3.closure_le {R : St → St → Prop} (sy : ∀ {G H : St}, R G H → R H G)
    (tr : ∀ {G H K : St}, R G H → R H K → R G K)
    (hgen : ∀ {G H : St}, Gen3 G H → R G H)
    (hwr : ∀ (G : St) (f g : Nat → Nat), IsRw G.n f g → G.WF → R G (rename G f)) :
    ∀ {G H : St}, GenW3 G H → R G H := by
  intro G H h
  induction h with
  | gen g => exact hgen g
  | writing G f g h hw => exact hwr G f g h hw
  | symm _ ih => exact sy ih
  | trans _ _ ih1 ih2 => exact tr ih1 ih2

/-- The generated sameness with rewriting keeps well-formedness both ways and, from a
well-formed state, is contained in `SameW3`. -/
theorem GenW3.wf_and_sameW3 {G H : St} (h : GenW3 G H) :
    (G.WF ↔ H.WF) ∧ (G.WF → SameW3 G H) :=
  GenW3.closure_le (R := fun G H => (G.WF ↔ H.WF) ∧ (G.WF → SameW3 G H))
    (fun p => ⟨p.1.symm, fun hH => (p.2 (p.1.2 hH)).symm (p.1.2 hH) hH⟩)
    (fun p q => ⟨p.1.trans q.1, fun hG => (p.2 hG).trans (q.2 (p.1.1 hG)) hG (p.1.1 hG)⟩)
    (fun g => ⟨g.wf_iff, fun _ => g.same3.sameW3⟩)
    (fun _ f g hr hw => ⟨⟨fun _ => rename_wf hr hw, fun _ => hw⟩,
      fun _ => ⟨f, g, hr, Same3.refl _⟩⟩) h

/-- The generated sameness with rewriting keeps well-formedness, both ways. -/
theorem GenW3.wf_iff {G H : St} (h : GenW3 G H) : G.WF ↔ H.WF :=
  h.wf_and_sameW3.1

/-- On well-formed states the sameness generated by the seed-23 clauses together with rewriting
is `SameW3`. -/
theorem genW3_iff_sameW3 {G H : St} (hG : G.WF) (hH : H.WF) : GenW3 G H ↔ SameW3 G H :=
  ⟨fun h => h.wf_and_sameW3.2 hG, fun ⟨f, g, hr, s⟩ =>
    (GenW3.writing G f g hr hG).trans
      (GenW3.gen ((gen3_iff_same3 (rename_wf hr hG) hH).2 s))⟩

/-- `c` is the fewest changes from the empty state to a state of the result of `G`, the result
taken up to rewriting of the terms as well. -/
def Cost3W (G : St) (c : Nat) : Prop :=
  (∃ H, SameW3 H G ∧ Reach empty H c) ∧ ∀ H k, SameW3 H G → Reach empty H k → c ≤ k

/-- A sequence of changes from the empty state to a state of the result of `G` in some writing
gives a sequence, no longer, to a state of the result of `G` at the fixed writing: rewrite
the last state and take its plain state. -/
theorem reach_fixed_writing {G K : St} {k : Nat} (sK : SameW3 K G) (rK : Reach empty K k) :
    ∃ K' k', k' ≤ k ∧ Same3 K' G ∧ Reach empty K' k' := by
  obtain ⟨f, g, hr, s⟩ := sK
  have hK := rK.wf empty_wf
  have short : phi (rename K f) ≤ k := by
    rw [phi_rename hr hK]
    exact phi_le_of_reach_empty rK
  obtain ⟨P, sP, rP⟩ := reached_at_phi (rename_wf hr hK) s
  exact ⟨P, phi (rename K f), short, sP, rP.reach⟩

/-- The cost is the same in every writing: the fewest changes to a result at a fixed writing is
the fewest changes to it with rewritings of the terms allowed. -/
theorem cost3_every_writing {G : St} {c : Nat} : Cost3 G c ↔ Cost3W G c := by
  constructor
  · intro h
    refine ⟨h.1.elim fun H hH => ⟨H, hH.1.sameW3, hH.2⟩, fun K k sK rK => ?_⟩
    obtain ⟨K', k', le, s', r'⟩ := reach_fixed_writing sK rK
    exact Nat.le_trans (h.2 K' k' s' r') le
  · intro h
    obtain ⟨H, sH, rH⟩ := h.1
    obtain ⟨K', k', le, s', r'⟩ := reach_fixed_writing sH rH
    have e : k' = c := Nat.le_antisymm le (h.2 K' k' s'.sameW3 r')
    exact ⟨⟨K', s', e ▸ r'⟩, fun K k sK rK => h.2 K k sK.sameW3 rK⟩

/-! ## The exchange of the two relations and the seed-23 cost -/

/-- The exchange keeps the seed-23 sameness. -/
theorem same3_swap {G H : St} (h : Same3 G H) : Same3 (swap G) (swap H) := by
  obtain ⟨hn, g, hg⟩ := h
  refine ⟨hn, fun x => - g x, fun x y hx hy => ?_⟩
  calc excess (swap G) x y = - excess G x y := excess_swap G x y
    _ = - (excess H x y + (g x - g y)) := congrArg (- ·) (hg x y hx hy)
    _ = - excess H x y + (- g x - - g y) := by omega
    _ = excess (swap H) x y + (- g x - - g y) := by rw [excess_swap]

/-- The exchange keeps the seed-23 cost. -/
theorem cost3_swap {G : St} {c : Nat} (h : Cost3 G c) : Cost3 (swap G) c :=
  ⟨h.1.elim fun H hH => ⟨swap H, same3_swap hH.1, reach_swap hH.2⟩, fun K k sK rK =>
    h.2 (swap K) k (swap_swap G ▸ same3_swap sK) (reach_swap rK)⟩

/-! ## Two additions that undo each other -/

/-- Two additions of atoms on present terms are a sequence of two changes. -/
theorem reach_add_add (G : St) (a b : Atom) (ha : a.x < G.n ∧ a.y < G.n)
    (hb : b.x < G.n ∧ b.y < G.n) : Reach G ((G.add a).add b) 2 :=
  Reach.step (Reach.single (Step.add G a ha.1 ha.2)) (Step.add (G.add a) b hb.1 hb.2)

/-- On two terms, adding `1 s 0` and then `0 r 1` (or `0 s 1` and then `1 r 0`) is two changes
that end in the result they started from: together they raise one term. -/
theorem two_additions_undo3 {G : St} (hn : G.n = 2) :
    (Reach G ((G.add ⟨.s, 1, 0⟩).add ⟨.r, 0, 1⟩) 2 ∧
      Same3 ((G.add ⟨.s, 1, 0⟩).add ⟨.r, 0, 1⟩) G) ∧
    (Reach G ((G.add ⟨.s, 0, 1⟩).add ⟨.r, 1, 0⟩) 2 ∧
      Same3 ((G.add ⟨.s, 0, 1⟩).add ⟨.r, 1, 0⟩) G) := by
  obtain ⟨n, A⟩ := G
  have two : n = 2 := hn
  subst two
  exact ⟨⟨reach_add_add _ _ _ ⟨Nat.one_lt_two, Nat.zero_lt_two⟩ ⟨Nat.zero_lt_two, Nat.one_lt_two⟩,
      (same3_raise ⟨2, A⟩ 0).symm⟩,
    ⟨reach_add_add _ _ _ ⟨Nat.zero_lt_two, Nat.one_lt_two⟩ ⟨Nat.one_lt_two, Nat.zero_lt_two⟩,
      (same3_raise ⟨2, A⟩ 1).symm⟩⟩

/-- In seed 22 the same two additions do not return: the excess at `(0, 1)` has gone up by
one. -/
theorem two_additions_not_undone22 (G : St) :
    ¬ Same ((G.add ⟨.s, 1, 0⟩).add ⟨.r, 0, 1⟩) G := by
  intro h
  have := (same_iff_excess.1 h).2 0 1
  simp only [excess, St.add, count_cons_if, atom_ite] at this
  simp at this
  omega

/-! ## Negative fixtures -/

/-- No terms, and still `0 r 0` asserted: not well formed. -/
def strayLoop : St := ⟨0, [⟨.r, 0, 0⟩]⟩

/-- Well-formedness is needed in `gen3_iff_same3` and in `step_not_same3`: `strayLoop` and the
empty state are the same seed-23 result (no present term carries an excess), no generated
sameness relates them, and one change (removing the stray assertion) leads from one to the
other. -/
theorem wf_needed :
    Same3 strayLoop empty ∧ ¬ Gen3 strayLoop empty ∧ Step strayLoop empty := by
  refine ⟨⟨rfl, fun _ => 0, fun x _ hx _ => absurd hx (Nat.not_lt_zero x)⟩, fun h => ?_, ?_⟩
  · have hw : strayLoop.WF := h.wf_iff.2 empty_wf
    exact absurd (hw ⟨.r, 0, 0⟩ List.mem_cons_self).1 (Nat.not_lt_zero 0)
  · have st := Step.remove strayLoop ⟨.r, 0, 0⟩ List.mem_cons_self
    simp only [St.remove, strayLoop, del_cons_self] at st
    exact st

/-- `WdpBatch4.Same23` read on the whole excess functions is not the seed-23 sameness of states
with finitely many terms: `pairK 1` (term `0` raised once on two terms) is the same seed-23
result as the two terms asserting nothing, but no `g` relates the two excess functions at every
pair of naturals, because pairs with the absent term `2` force `g 0 = g 1`. The bridge
therefore goes to the windowed `MarkedGaugeTransport.SameFixed` (`same3_iff_sameFixed`). -/
theorem same23_needs_window :
    Same3 (pairK 1) ⟨2, []⟩ ∧ ¬ Same (pairK 1) ⟨2, []⟩ ∧
      ¬ WdpBatch4.Same23 (excess (pairK 1)) (excess ⟨2, []⟩) := by
  refine ⟨pairK_nothing 1, fun h => ?_, ?_⟩
  · have := (same_iff_excess.1 h).2 0 1
    rw [excess_pairK] at this
    have z : excess ⟨2, []⟩ 0 1 = 0 := rfl
    rw [z] at this
    simp at this
  · rintro ⟨g, hg⟩
    have a := hg 0 1
    have b := hg 0 2
    have c := hg 1 2
    have z : ∀ u v, excess ⟨2, []⟩ u v = 0 := fun _ _ => rfl
    rw [excess_pairK, z] at a b c
    simp at a b c
    omega

/-- Two-term fixtures for `fewest_two_iff`: with `0 r 1` and `1 r 0` the two excesses have the
same sign and the state asserts the fewest; `pairK 1` (`0 r 1` and `1 s 0`) asserts no pair in
both relations, has excesses of opposite signs, and does not assert the fewest; and a state
asserting a pair in both relations does not assert the fewest whatever its signs. -/
theorem fewest_two_fixtures :
    Fewest ⟨2, [⟨.r, 0, 1⟩, ⟨.r, 1, 0⟩]⟩ ∧
    (together (pairK 1).A = [] ∧ ¬ Fewest (pairK 1)) ∧
    (((0 : Int) ≤ excess ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩ 0 1 ∧
        (0 : Int) ≤ excess ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩ 1 0) ∧
      ¬ Fewest ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩) := by
  refine ⟨?_, ⟨by decide, fun h => ?_⟩, ⟨by decide, by decide⟩, fun h => ?_⟩
  · exact (fewest_two_iff (G := ⟨2, [⟨.r, 0, 1⟩, ⟨.r, 1, 0⟩]⟩) (wf_of_check (by decide)) rfl
      (by decide)).2 (Or.inl ⟨by decide, by decide⟩)
  · have := (fewest_two_iff (pairK_wf 1) (raiseN_n ⟨2, []⟩ 0 1) (by decide)).1 h
    rw [excess_pairK, excess_pairK] at this
    simp at this
  · exact absurd h.plain (by decide)

/-- The hypotheses of `phi_cost_step_le` are weaker than those of `fewest_step_cost_le`: the
two-term state asserting `0 r 0` and `0 s 0` is well formed, has `phi` equal to the cost of its
result (2), and does not assert the fewest. -/
theorem phi_cost_without_fewest :
    St.WF ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩ ∧
      Cost3 ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩ (phi ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩) ∧
      ¬ Fewest ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩ :=
  ⟨wf_of_check (by decide),
    cost3_two (G := ⟨2, [⟨.r, 0, 0⟩, ⟨.s, 0, 0⟩]⟩) (wf_of_check (by decide)) rfl,
    fun h => absurd h.plain (by decide)⟩

/-- The bound of `fewest_step_cost_le` is met and its hypotheses hold together: two terms
asserting nothing assert the fewest and cost 2; adding a term is one change; the outcome costs
3. The odd move of `step_cost3_odd` is `2 + 3`. -/
theorem fewest_step_fixture :
    Fewest ⟨2, []⟩ ∧ Step ⟨2, []⟩ ⟨3, []⟩ ∧ Cost3 ⟨2, []⟩ 2 ∧ Cost3 ⟨3, []⟩ 3 := by
  have h := adding_a_term_raises_the_cost 0
  exact ⟨(fewest_two_iff (nothing_wf 2) rfl rfl).2 (Or.inl ⟨by decide, by decide⟩),
    h.1, h.2.1, h.2.2⟩

/-- Exchange of the two present terms `0` and `1`. -/
def flip01 (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else x

/-- `flip01` is a rewriting of two terms, its own inverse. -/
theorem flip01_isRw : IsRw 2 flip01 flip01 := by
  have lt : ∀ x, x < 2 → flip01 x < 2 := by decide
  have back : ∀ x, x < 2 → flip01 (flip01 x) = x := by decide
  exact ⟨lt, lt, back, back⟩

/-- Rewriting is a real extra clause: the loop `0 r 0` and the loop `1 r 1` on two terms are one
result once the terms may be rewritten, and two results at a fixed writing (loops are kept by
`Same3`). -/
theorem rewriting_fixture :
    SameW3 ⟨2, [⟨.r, 0, 0⟩]⟩ ⟨2, [⟨.r, 1, 1⟩]⟩ ∧ ¬ Same3 ⟨2, [⟨.r, 0, 0⟩]⟩ ⟨2, [⟨.r, 1, 1⟩]⟩ := by
  refine ⟨⟨flip01, flip01, flip01_isRw, Same3.refl _⟩, fun h => ?_⟩
  have := h.loop (x := 0) (by decide)
  exact absurd this (by decide)

end WitnessedDifference.GaugeCostDistance
