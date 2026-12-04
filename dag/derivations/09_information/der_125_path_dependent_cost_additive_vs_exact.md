---
id: "DER-125"
code: "L57-PATH-DEPENDENT-COST-ADDITIVE-VS-EXACT"
title: "Additive Versus Exact Costs, Commit-Span Countermodel, and a Minimal Closed-Not-Exact Passage Machine"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.PathDependentCost"
lean_file: "fm/lean/Math/WitnessedDifference/PathDependentCost.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_path_dependent_cost_verification.json"
parents:
  - "TFQ-0699"
  - "OWE-01"
  - "OWE-03"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_path_dependent_cost_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-125: Additive Versus Exact Costs, Commit-Span Countermodel, and a Minimal Closed-Not-Exact Passage Machine

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction. The module states which costs over a one-item-at-a-time action are additive, which are exact (a difference of a state functional), and gives small decided countermodels where an additive cost is not exact. It is not a performed witnessing, makes no claim about any real process and has no physical reading.

**The model.** A step function `step : S → I → S` is applied left to right along a list of items (a route); `act step s d` is the end state. A cost is `c : S → List I → Int`. It is additive when `c s (d ++ e) = c s d + c (act step s d) e`. It is exact when `c s d = P (act step s d) − P s` for some state functional `P`. An edge sum is `edgeSum w step s d = Σ w(state, item)` along the route.

**What is derived.**

1. Additive costs are exactly edge weightings: an additive cost is zero on the empty route, equals the edge sum of its single-move restriction, and every edge sum is additive.
2. An exact cost agrees on routes with equal endpoints. So two such routes with different totals refute exactness for every functional.
3. With a transitive, antisymmetric order and non-decreasing moves, a directed closed walk is stationary. Reflexivity is not used.
4. Span countermodel on `Nat × Bool` with moves `grow` and `commit`: on a commuting square, commit-early costs `n` and commit-late costs `n + 1`. The span cost is additive, reads the state and is not exact; the unit count gives equal totals on the same square.
5. A minimal passage machine (events `setBudget n`, `setLicense b`): the state-change count `writes` agrees on every commuting square, yet is not exact, because the budget loop returns to its start at cost 2. The loop is not joined by adjacent commuting swaps to any history of cost 0, the empty one included.
6. The `Nat` truncated difference of a functional is not additive in general, and is additive under monotonicity.

**Minima: none.** No minimum or lower bound is stated in this module.

## §2. Derivation

Step 1 (additive is edge sum). `additive_empty_zero`: `Additive step c → c s [] = 0`. `additive_eq_edgeSum`: `Additive step c → c s d = edgeSum (fun s i => c s [i]) step s d`. `edgeSum_additive`: `Additive step (edgeSum w step)`.

Step 2 (exactness test). `exact_agrees_on_routes`: `Exact step c` and `act step s d = act step s e` give `c s d = c s e`. `not_exact_of_routes`: equal endpoints and `c s d ≠ c s e` give `¬ Exact step c`.

Step 3 (closed walks). `closed_walk_stationary`: from `trans`, `anti`, `mono : ∀ s i, le s (step s i)` and `act step s (p ++ q) = s`, conclude `act step s p = s`. `closed_walk_instance` is a non-vacuity instance on the `Nat` order. Fixtures: `closed_walk_needs_anti` (a total preorder on `Bool`: closed and not stationary), `closed_walk_needs_mono` (a move that decreases), `closed_walk_needs_trans` (an antisymmetric non-transitive relation on `Fin 3`).

Step 4 (span). `span_square_commutes (n)`: `[commit, grow]` and `[grow, commit]` end in the same state from `(n, false)`. `span_early`: the first costs `n`. `span_late`: the second costs `n + 1`. `span_prices_order`: the totals differ. `span_additive`, `span_reads_state` (`span (0, false) commit ≠ span (1, false) commit`), `span_not_exact` (by step 2). `unit_count_blind`: the unit weighting gives equal totals.

Step 5 (passage machine). `writes_closed`: `Closed step (edgeSum writes step)`, where `Closed` is agreement of the totals of `[a, b]` and `[b, a]` on every commuting square. `loop_returns`: `act step (0, true) loop = (0, true)`. `writes_loop_cost`: the loop costs 2. `writes_not_exact`. `cell_cost`: histories joined by `Cell` (chains of adjacent commuting swaps, the commuting tested at the state reached by the prefix) have equal `writes` totals. `cannot_erase_loop`:

    act step (0, true) loop = (0, true) ∧ edgeSum writes step (0, true) loop = 2
      ∧ ∀ m, edgeSum writes step (0, true) m = 0 → ¬ Cell (0, true) loop m.

`cell_instance` shows that swaps exist. `cell_length` and `nonempty_not_erased` are the separate general length fact: no nonempty history is joined to the empty one. `writes_swap_needs_commute`: a non-commuting pair gets different write totals.

Step 6 (truncation). `natDiff_not_additive`: a decided countermodel. `natDiff_additive_of_diff`: additivity at `d ++ e` under the two inequalities `P s ≤ P (act step s d)` and `P (act step s d) ≤ P (act step (act step s d) e)`. `natDiff_additive_of_mono`: additivity under global monotonicity. `natDiff_additive_needs_mono`: the countermodel violates monotonicity. The signed `Int` difference of the same functional is additive by a telescoping that is cited to `SemiringTransport` and not restated; the failure is the truncation alone.

## §3. Lean Correspondence

Module `WitnessedDifference.PathDependentCost` in `fm/lean/Math/WitnessedDifference/PathDependentCost.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_path_dependent_cost_verification.json`: the receipt records 35 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 12; none: 17; propext: 6. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 35 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `additive_empty_zero`
- `additive_eq_edgeSum`
- `edgeSum_additive`
- `exact_agrees_on_routes`
- `not_exact_of_routes`
- `closed_walk_stationary`
- `closed_walk_instance`
- `span_square_commutes`
- `span_early`
- `span_late`
- `span_prices_order`
- `span_additive`
- `span_reads_state`
- `span_not_exact`
- `unit_count_blind`
- `writes_closed`
- `writes_loop_cost`
- `loop_returns`
- `writes_not_exact`
- `cell_cost`
- `cannot_erase_loop`
- `cell_instance`
- `cell_length`
- `nonempty_not_erased`
- `natDiff_not_additive`
- `natDiff_additive_of_diff`
- `natDiff_additive_of_mono`
- `closed_walk_needs_anti`
- `closed_walk_needs_mono`
- `closed_walk_needs_trans`
- `writes_swap_needs_commute`
- `natDiff_additive_needs_mono`

Supporting statements bound to the node: `act_append`, `le_act`, `writes_closed_instance`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03).

Edges:

- from `TFQ-0699` (extends_to): sits beside SemiringTransport (telescoping, coboundary_trivial_holonomy) without importing it; adds the converse side: additive costs that are not exact.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-03` (requires_admission): Costs are Int-valued and additivity along concatenation is the declared target.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, from `research/path_dependent_cost/lean/PathDependentCost/Cochain.lean`, `textbook/path_lab/11_local_agreement_and_global_values.md`, `textbook/path_lab/costs_lean.py` and `research/reach_additivity/lean/ReachAdditivity/Additive.lean`.

Differences from the source, as recorded: the source's passage machine rests on a sealed trace algebra (66 declarations) that is not rebuilt; the smallest local machine stating the same fact is built instead, and the source statements are restated on it, not transported. The source's `exact_closed` and `budgetDelta_exact`, the item-count non-difference and the diff telescoping are cited to `SemiringTransport.holonomy_telescope` and `SemiringTransport.coboundary_trivial_holonomy` (TFQ-0699) and not restated. The source's reflexivity hypothesis for closed walks is dropped.

Named modelling inputs without a catalogue key (not Lean axioms): the order laws as hypotheses; the chosen carrier `Nat × Bool` and weighting `span`; the chosen passage machine; `Cell` as adjacent commuting swaps; `Closed` as agreement on commuting squares; the supplied `Nat` functional of the truncation fixture.

The module sits beside the additive cost target (`S5_additive_cost_target`, owed by OWE-03): costs are `Int`-valued and additivity along concatenation is the declared target, not a derived fact.

## §6. Limits and What Is Not Claimed

- No minimum is stated. Nothing here is a count minimum.
- `cannot_erase_loop` is about the relation `Cell` on this machine: adjacent swaps of commuting events. It says nothing about other notions of equivalence of histories, and nothing about the source's sealed trace algebra.
- `span_not_exact` is established at the instance the Lean uses (the header says `n = 0`); the square statements hold for every `n`.
- OPEN/OWED, as recorded: classification of every non-self cycle; whether a finite candidate list exhausts the additive weightings; any link from the local machine to the sealed trace algebra.
- Not claimed: any reading of cost as energy, work or entropy.

## §7. Discrepancies between the DAG Text and the Lean

None found between the DAG statement and the Lean statements. One point inside the Lean module header itself: its "Differences from the legacy" list says in one bullet that for `cannot_erase_loop` "here the invariant is length (`cell_length`)" and in a later bullet that "the loop statement uses the cost invariant of adjacent commuting swaps, and the length fact is carried separately". The Lean module header comment is therefore inconsistent on this point; the module summary at its top agrees with the second bullet. The theorem has the cost-invariant reading: its statement (quoted in §2, step 5) quantifies over histories `m` of cost 0 and concludes `¬ Cell (0, true) loop m`, and its derivation applies `cell_cost` (equal `writes` totals across `Cell`) to the loop cost 2. `cell_length` is not used in it. The length fact, that no nonempty history is joined to the empty one, is separate (`cell_length`, `nonempty_not_erased`). The DAG text agrees with the cost-invariant reading. The Lean file is not edited in this change; the first bullet of its header is the wording to correct there.
