---
id: "DER-152"
code: "CW-ADAPTIVE-QUERY-BUDGET-DEPTH-2-VERSUS-FIXED-3"
title: "Adaptive Query Budget: Exact Plan Depth, Leaf Soundness, and Depth 2 versus Fixed Panel 3 on One Fixture"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.AdaptiveQueryBudget"
lean_file: "fm/lean/Math/WitnessedDifference/AdaptiveQueryBudget.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_adaptive_query_budget_verification.json"
parents:
  - "OWE-01"
  - "DER-117"
  - "DER-26"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_adaptive_query_budget_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-152: Adaptive Query Budget: Exact Plan Depth, Leaf Soundness, and Depth 2 versus Fixed Panel 3 on One Fixture

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification (a budgeted query procedure and its exact depth), with a decided fixture. It is not a structural obstruction for arbitrary query families, not a performed witnessing, and not a statement about any agent, institution or system.

**The model.** A belief is a list of worlds `s : List W`. A query `q : Q` answers a world by `observe q w : Bool`; queries are deterministic and non-destructive. `branch` keeps the worlds of a belief that give a stated answer. A plan is a binary tree (`leaf`, or `ask q no yes`) with a `depth`. A plan is valid on `s`, against an allowed query list and a supplied predicate `done` on beliefs, when it asks only allowed queries and every leaf belief satisfies `done`. `possible n s` is defined by recursion on the budget `n`: done now, or some allowed query splits `s` into two branches that are both possible with budget `n − 1`.

**What is derived.**

1. The budget recursion is exact: `possible n s` holds iff some valid plan on `s` has depth at most `n`. So a rejected budget excludes every plan of that depth.
2. Soundness along the true world: following a valid plan on the answers of a world `w ∈ s`, the leaf belief contains `w` and satisfies `done`. With `done` = "at most one world", every world in the leaf equals `w`.
3. **Two minima on one fixture.** Worlds `0 … 3`; queries `0, 1, 2` with answer rows `(0,0,1,1)`, `(0,1,0,0)`, `(0,0,0,1)`. Task for both: identify the world exactly (at most one world left). Cost measure for both: the worst-case number of queries asked (plan depth for adaptive plans, panel length for fixed panels).
   - Comparison class A: adaptive plans over the three declared queries on the belief `[0,1,2,3]`. Minimum: 2.
   - Comparison class B: fixed panels, that is, lists of declared queries asked without looking at answers. Minimum: 3 (no panel of length at most 2 identifies; the panel `[0,1,2]` does).

   Both values are for this fixture only.
4. Negative fixtures on the allowed list: with an empty allowed list even budget 4 is refused; without query 0 every budget up to 4 is refused.

## §2. Derivation

Step 1 (exactness of the recursion). `possible_iff_bounded_plan`, for arbitrary `observe`, allowed list, `done`, `n` and `s`:

    possible observe allowed done n s = true ↔ ∃ p, valid observe allowed done p s ∧ depth p ≤ n.

`rejected_budget_excludes_plan`: `possible … n s = false → ¬ ∃ p, valid … p s ∧ depth p ≤ n`.

Step 2 (soundness). `actual_world_retained`: `w ∈ s → w ∈ leafBelief observe w p s`. `valid_reaches_leaf`: a valid plan gives `done (leafBelief observe w p s) = true`. `leaf_sound` combines them. `leaf_identifies`: with `done = atMostOne`, `w' ∈ leafBelief observe w p s → w' = w`.

Step 3 (adaptive minimum). `fixture_two_queries_suffice`: `possible fixtureObserve [0, 1, 2] atMostOne 2 fixtureWorlds = true`. `fixture_one_query_insufficient`: the same at budget 1 is `false`. `adaptive_minimum_two`: a valid plan of depth at most 2 exists and none of depth at most 1 does.

Step 4 (fixed minimum). `fixture_every_fixed_pair_collides`: for all declared `a, b < 3` there are distinct worlds `x, y < 4` with equal answers to both. `fixed_panel_minimum_three`: for every list `panel` of declared queries with `panel.length ≤ 2`, `¬ panelIdentifies panel`. `fixture_fixed_three_identify`: two worlds with equal answers to all three queries are equal. `panel_three_identifies`: `panelIdentifies [0, 1, 2]`.

Step 5 (negative fixtures). `fixture_empty_allowed_refuses`: `possible fixtureObserve [] atMostOne 4 fixtureWorlds = false`. `fixture_restricted_allowed_refuses`: `∀ k ≤ 4, possible fixtureObserve [1, 2] atMostOne k fixtureWorlds = false`.

## §3. Lean Correspondence

Module `WitnessedDifference.AdaptiveQueryBudget` in `fm/lean/Math/WitnessedDifference/AdaptiveQueryBudget.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_adaptive_query_budget_verification.json`: the receipt records 17 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 7; none: 7; propext: 3. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 17 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `possible_iff_bounded_plan`
- `rejected_budget_excludes_plan`
- `actual_world_retained`
- `valid_reaches_leaf`
- `leaf_sound`
- `leaf_identifies`
- `fixture_two_queries_suffice`
- `fixture_one_query_insufficient`
- `adaptive_minimum_two`
- `fixture_every_fixed_pair_collides`
- `fixed_panel_minimum_three`
- `fixture_fixed_three_identify`
- `panel_three_identifies`
- `fixture_empty_allowed_refuses`
- `fixture_restricted_allowed_refuses`

Supporting statements bound to the node: `single_member_unique`, `panel_within_pair_fails`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-117` (extends_to): sits beside the adaptive test trees and cost fixture of ActionSufficiency without importing it; adds the exact budget recursion equal to bounded valid plans and the depth 2 versus fixed 3 fixture
- from `DER-26` (extends_to): sits beside the adaptive horizon statements without importing them; adds a budgeted query procedure with decided minima for adaptive plans and fixed panels

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of the CW repository at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, `papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean` (`possible_iff_bounded_plan`, `rejected_budget_excludes_plan`, `actual_world_retained`, `valid_reaches_checked_leaf` and the fixture theorems), with `papers/000_relational_reasoning_and_rsi_impossibility/code/tests/test_finite_limits.py` (`test_adaptive_two_queries_versus_fixed_three`); `code/finite_limits.py` was read for the claim only.

Differences from the source, as recorded: beliefs are lists, not Mathlib `Finset`, and no decidable equality on worlds is used; the real-valued `checked_leaf_error` and `informative_branch_card_lt` are not carried (`leaf_sound` is the version for an arbitrary supplied leaf property); the fixed-panel minimum is quantified over every list of at most two declared queries, where the source quantifies over ordered pairs; the source's `fixture_no_allowed_query_refuses` states the empty allowed list and is carried under the name `fixture_empty_allowed_refuses`.

Named modelling inputs (not Lean axioms): `fixtureObserve` is a default-else definition (every query number at least 2 gives the row of query 2, so the bounds `a < 3` only scope the panel statements to the declared queries); the chosen carrier (worlds `0 … 3`, queries `0 … 2` in the fixture, arbitrary types in the general theorems); Boolean, deterministic, non-destructive queries; `done` supplied; beliefs as lists.

The edges from DER-117 and DER-26 record neighbouring statements; neither module is imported.

## §6. Limits and What Is Not Claimed

- The values 2 and 3 are for one query table on four worlds. No general gap between adaptive and fixed querying is stated.
- The general theorems of steps 1 and 2 do hold for arbitrary types, queries and `done`; they give the exact depth for a given instance and no closed form.
- OPEN/OWED, as recorded: tolerance and the Python `optimal_queries` optimiser; other query tables or carriers; non-Boolean queries.
- Not claimed: any information-theoretic bound such as a logarithm of the number of worlds; any reading about agents or institutions.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
