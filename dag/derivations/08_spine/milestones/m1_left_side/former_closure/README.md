# DER-12100 · Former closure: one grammar for DER-401's third comparison class, enlarged

Milestone 1 (the left side), sub-derivation 2 of
[`top_ten_milestones.md`](../../top_ten_milestones.md). Lean:
[`fm/lean/Math/WitnessedDifference/FormerClosure.lean`](../../../../../../fm/lean/Math/WitnessedDifference/FormerClosure.lean),
20 theorems, core only (`Quot.sound` in the function, Π and W cases; no `propext`).

## Record

| Kind | Entry |
|---|---|
| Claim | Over a supplied sort with at most one point, every carrier of the grammar `Formed` has at most one point (`formed_atMostOne`). |
| Evidence | Lean module above; receipt [`evidence/lean.json`](evidence/lean.json); Rust replay `test_former_closure.rs` on explicit finite carriers; 12 statement mutations in `test_former_closure_mutations.rs`, all refused. |
| Run | `lake build WitnessedDifference.FormerClosure`; `cargo test --offline -p checks_g09 --test test_former_closure`; with `OMEGA_TEST_LEAN_MUTATIONS=1`, `--test test_former_closure_mutations`. |
| Authority | None beyond these checks. The comparison class is declared here; nothing outside it is claimed. |

## Why a new grammar

DER-401 has a deep `Code` (atom, Unit, Empty, product, arrow) and four separate one-step
lemmas (subtype, quotient, Σ, Π). The lemmas do not compose: a Σ over a quotient of
`X → X` whose fibres pair the proofs of a predicate with a W type over a subtype of `X` is
covered by no single statement there. `Formed X` is one inductive predicate over carriers
with twelve formers, and one induction shows closure for all of them.

| Former | Side condition | Fixture when the condition is dropped |
|---|---|---|
| `atom`, `unit`, `empty` | none | `atom_needs_hypothesis`: over `Bool` the atom has two points |
| `proof P` (`PLift P`) | none | — |
| `prod` | both factors formed | — |
| `arrow A` | codomain formed, domain arbitrary | — |
| `subtype p`, `quot r` | carrier formed, predicate or relation arbitrary | — |
| `sigma B` | index formed and every fibre formed | `sigma_index_needed`: `Σ _ : Bool, Unit` has two points |
| `pi A B` | every fibre formed, domain arbitrary | `pi_fibres_needed`: `Unit → Bool` has two points |
| `wtype B` | shape sort formed, arities arbitrary | `wtype_shape_needed`: `W Bool (fun _ => Empty)` has two points |
| `onto f` | `f` onto, source formed | — |

`code_formed` shows DER-401's `Code` is a part of `Formed`, and `interp_atMostOne_again`
recovers DER-401's `interp_atMostOne` from the new closure.

## What it says about the left side

* The three boundaries DER-401 names stay outside, as consequences of closure rather than
  exclusions written into the grammar: `bool_not_formed`, `prop_not_formed`,
  `sum_not_formed`, `option_not_formed`.
* Prop's two roles are kept apart (`prop_roles_apart`): the proofs of any one proposition
  are formed, the sort of propositions is not. Proof use inside one proposition adds no
  two-ness; Prop used as a carrier of propositions does. This is the "Audit Prop's role"
  proposal of the plan, answered for this comparison class.
* `wtype` is the one recursive inductive in the grammar. A single-constructor recursive
  type with a formed shape sort has at most one tree (`atMostOne_w`), so recursion alone
  does not supply two-ness here; two constructors do (`option_two`, `bool_two`).

## Terms

`holds_on`: `S0_lean_core_host`. The host's `Eq`, `Prop`, function types, `Quot` and
inductive types are supplied; `funext` (hence `Quot.sound`) is used.

## Not claimed

* OWE-201 (a host-wide statement) is not discharged. `Formed` is one declared comparison
  class; sum, Prop as a carrier and inductives with two or more constructors stay outside
  as boundaries.
* No minimality of the side conditions beyond the three fixtures; no parametricity argument.
* The Rust replay enumerates grammar terms of depth at most 2 over supplied sorts of size 0
  and 1 with listed parameter choices (domains up to size 3, every predicate and relation on
  the carrier, W depth up to 6). It is a receipt for those instances, not a proof.

## Lean and Rust correspondence

| Lean | Rust (`test_former_closure.rs`) |
|---|---|
| `formed_atMostOne`, `formed_not_two`, `formed_no_floor`, `atMostOne_plift`, `atMostOne_w` | `formed_carriers_have_at_most_one_point` |
| `atom_needs_hypothesis` | `the_hypothesis_on_the_supplied_sort_is_needed` |
| `bool_not_formed`, `prop_not_formed`, `sum_not_formed`, `option_not_formed` | `the_boundaries_have_two_points` |
| `sigma_index_needed`, `pi_fibres_needed`, `wtype_shape_needed`, `w_shape_reflected`, `fixtures_formed_when_conditions_hold` | `dropping_a_side_condition_gives_two_points` |
| `composite_atMostOne` | `w_types_reach_their_least_fixed_point` |
| `code_formed`, `interp_atMostOne_again`, `proof_formed`, `prop_roles_apart` | Lean only (statements about the grammar itself) |
