# DER-9303

- id: DER-9303
- seed: base
- pin commit: github.com/dbccpage/H3V7N5QF e38945d146faaa2c60dcae96cb6b6c6c5123bf38

Gap text: "Loop criterion only. The orbit census, the cost equality against explored rounds, and the answer tables have no witness. Basic.lean and Cost.lean are partial."

## Gap clauses

### Loop criterion only

Prior partial status of the base seed. The loop round on the three-orbit carrier is `loop_cost_equals_rounds`.

- witness: `WitnessedDifference.H3DischargeBase.loop_cost_equals_rounds`
- status: witnessed
- source paths: `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`

### Orbit census

The six-term census is not a Lean theorem. The live Rust walk is called, not re-coded.

- witness: `checks_g10::h3_close_base_second::base_orbit_census_matches_pin`, called by `checks_g10::h3_discharge_base::discharge_base`
- status: witnessed
- source paths: `code/xry/orbits.py`, `code/rust/checks/checks_g10/src/h3_close_base_second.rs`, `code/rust/checks/checks_g10/tests/h3_seed_base_second.rs`

### Cost equality against explored rounds

One concrete explored state (`exploredBoth`: two terms, both directions, nothing destroyed, round 1) matches the cost formula. The pin-bound exploration, including answer failures equal to 0, stays the live Rust function.

- witness: `WitnessedDifference.H3DischargeBase.explored_cost_equals_round`; `checks_g10::h3_close_base_second::base_exploration_cost_answers_and_frontier`, called by `discharge_base`
- note: `fm/lean/WitnessedDifference/H3AccountBase.lean` is not a DAG node and not a Lake root. This clause does not use it as a witness. The registered loop-cost witness is `WitnessedDifference.H3DischargeBase.loop_cost_equals_rounds`.
- status: witnessed
- source paths: `lean4/H3V7N5QF/Cost.lean`, `code/xry/cost.py`, `code/xry/explore.py`

### Answer tables

Cost 0 keeps the two anchors. Cost 1 keeps the loop. The Rust check builds the three orbits and filters by cost.

- witness: `WitnessedDifference.H3DischargeBase.answer_table_zero`, `WitnessedDifference.H3DischargeBase.answer_table_one`; `checks_g10::h3_discharge_base::base_answer_table`
- note: `fm/lean/WitnessedDifference/H3AccountBase.lean` is not a DAG node and not a Lake root. This clause does not use it as a witness.
- status: witnessed
- source paths: `lean4/H3V7N5QF/Basic.lean`, `code/xry/explore.py`, `code/xry/cost.py`

### Basic.lean and Cost.lean are partial

The derived claims above are witnessed on the three-orbit carrier and on one explored state. Helper lemmas of those two files are not each restated in `H3DischargeBase.lean`. Not restated here: `given_distinct`, `bra_not_refuted`, `bra_not_derived`, `two_states_on_given_terms`, `two_states_differ`, `passing_on_refutes_bra`, `image_loop_iff`, `identification_obstructed_iff`, `loop_survives_replacement`, `loop_survives_additions`, `only_removal_restores`, `Step.costA_le`, `Step.costB_le`, `fewest_changes_lower_A`, `fewest_changes_lower_B`, `givenA_to_givenB`, `givenB_to_givenA`. `fm/lean/WitnessedDifference/H3SeedBaseSecond.lean` and `fm/lean/WitnessedDifference/H3AccountBase.lean` are not DAG nodes and not Lake roots. This discharge does not restate those helpers, and those files are not witnesses of this node.

- witness: none for a lemma-by-lemma restatement
- status: still-open
- source paths: `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`

## Theorem names

- `WitnessedDifference.H3DischargeBase.answer_table_zero`
- `WitnessedDifference.H3DischargeBase.answer_table_one`
- `WitnessedDifference.H3DischargeBase.loop_cost_equals_rounds`
- `WitnessedDifference.H3DischargeBase.explored_cost_equals_round`

## Rust fns

- `checks_g10::h3_discharge_base::discharge_base`
- `checks_g10::h3_discharge_base::base_answer_table`
- called: `checks_g10::h3_close_base_second::base_orbit_census_matches_pin`
- called: `checks_g10::h3_close_base_second::base_exploration_cost_answers_and_frontier`

## Axioms

Lean 4.33.0 on `fm/lean/WitnessedDifference/H3DischargeBase.lean` exited 0. `#print axioms` for each theorem above: does not depend on any axioms. Those print lines were removed. The file ends at `end WitnessedDifference.H3DischargeBase`.

## full_recovery_honest

no

The orbit census, the one-state cost equality, and the three-orbit answer table are witnessed. `Basic.lean` and `Cost.lean` are not recovered lemma by lemma, so the file-level clause stays open. The six-term census is not a Lean theorem.

## Close

The seed row is recovery=partial. On the append-only comparison class, fewest_changes_lower_A and fewest_changes_lower_B bound the anchor costs. Historical remove and identify steps are not restated one by one.
