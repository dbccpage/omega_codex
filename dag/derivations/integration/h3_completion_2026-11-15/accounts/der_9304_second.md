# DER-9304

- id: DER-9304
- seed: second
- pin commit: github.com/dbccpage/H3V7N5QF e38945d146faaa2c60dcae96cb6b6c6c5123bf38

Gap text: "Only-if carrying map and split monotonicity. The converse, the pair search, Second/Cost.lean, and Second/Rename.lean have no live home."

## Gap clauses

### Only-if carrying map

The only-if direction is not a theorem of the registered module `WitnessedDifference.H3DischargeSecond`. `fm/lean/WitnessedDifference/H3SeedBaseSecond.lean` is not a DAG node and not a Lake root, so it is not a witness of this node.

- witness: none on the registered module
- status: still-open
- source paths: `lean4/Second/Carry.lean`

### Split monotonicity

Already live outside this discharge. Not restated here.

- witness: `WitnessedDifference.CarryingMapObstruction.split_mono`, `WitnessedDifference.CarryingMapObstruction.least_split_mono`
- status: witnessed
- source paths: `fm/lean/WitnessedDifference/CarryingMapObstruction.lean`, `lean4/Second/Step.lean`

### The converse

On the arb edge `(0, 1)`: one swap of 0 and 1 is not a return, and the same swap again returns the edge.

- witness: `WitnessedDifference.H3DischargeSecond.carrying_converse` (`one_rename_does_not_return`, `two_renames_return`)
- note: that witness is the arb edge. The general merge case is not a theorem of this module. `fm/lean/WitnessedDifference/H3AccountSecond.lean` and `fm/lean/WitnessedDifference/H3SeedBaseSecond.lean` are not DAG nodes and not Lake roots.
- status: witnessed for the arb edge `(0, 1)`
- source paths: `lean4/Second/Carry.lean`

### The pair search

The bound-3 carrying pair search is called, not re-coded. It is not a Lean theorem.

- witness: `checks_g10::h3_close_base_second::second_carrying_pair_search_matches_pin`, called by `checks_g10::h3_discharge_second::discharge_second`
- status: witnessed
- source paths: `code/second/reach.py`, `code/rust/checks/checks_g10/src/h3_close_base_second.rs`, `code/rust/checks/checks_g10/tests/h3_seed_base_second.rs`

### Second/Cost.lean

On one concrete state (terms 0 and 1, assertion `(0, 1)`), adding the reverse assertion raises the size by 1.

- witness: `WitnessedDifference.H3DischargeSecond.concrete_size_gap`
- status: witnessed for that one state
- source paths: `lean4/Second/Cost.lean`, `code/second/cost.py`

Helper lemmas of `lean4/Second/Cost.lean` are not each restated. Not restated here: `Step3.size_le`, `Reach3.size_le`, `fewest_changes3_lower_A`, `fewest_changes3_lower_B`, `reach3_by_additions`, `additions_count`, `fewest_changes3_A`, `fewest_changes3_B`, `oneTerm_unreachable_A`, `oneTerm_unreachable_B`, `lostA_eq_zero_of_reach3`, `costA_eq_size_of_reach3`. `fm/lean/WitnessedDifference/H3SeedBaseSecond.lean` is not a DAG node and not a Lake root. Those statements are not witnesses of this node.

- witness: none for a lemma-by-lemma restatement
- status: still-open
- source paths: `lean4/Second/Cost.lean`

### Second/Rename.lean

One concrete transposition, `swap01` on `{0, 1}`, on one concrete state. The size is unchanged, and the step image is the swapped step. No `Equiv.Perm`.

- witness: `WitnessedDifference.H3DischargeSecond.size_unchanged_under_swap`, `WitnessedDifference.H3DischargeSecond.step_image_is_swapped_step`; the same transposition is computed by `checks_g10::h3_discharge_second::swap_rename_preserves_one_edge`
- status: witnessed for that one state and that one step
- source paths: `lean4/Second/Rename.lean`, `code/second/reach.py`

Helper lemmas of `lean4/Second/Rename.lean` are not each restated. Not restated here: `Step3.rename`, `Reach3.rename`, `size_rename` for an arbitrary injective map, `rename_symm_apply`, `exists_perm_of_ne`, `result_iff_A`, `result_iff_B`, `fewest_changes3_every_writing_A`, `fewest_changes3_every_writing_B`.

- witness: none for a lemma-by-lemma restatement
- status: still-open
- source paths: `lean4/Second/Rename.lean`

## Theorem names

- `WitnessedDifference.H3DischargeSecond.one_rename_does_not_return`
- `WitnessedDifference.H3DischargeSecond.two_renames_return`
- `WitnessedDifference.H3DischargeSecond.carrying_converse`
- `WitnessedDifference.H3DischargeSecond.size_unchanged_under_swap`
- `WitnessedDifference.H3DischargeSecond.step_image_is_swapped_step`
- `WitnessedDifference.H3DischargeSecond.concrete_size_gap`

## Rust fns

- `checks_g10::h3_discharge_second::discharge_second`
- `checks_g10::h3_discharge_second::swap_rename_preserves_one_edge`
- called: `checks_g10::h3_close_base_second::second_carrying_pair_search_matches_pin`

## Axioms

Lean 4.33.0 on `fm/lean/WitnessedDifference/H3DischargeSecond.lean` exited 0. `#print axioms` for each theorem above: does not depend on any axioms. Those print lines were removed. The file ends at `end WitnessedDifference.H3DischargeSecond`.

## full_recovery_honest

no

The concrete converse, the pair-search call, the one-state size gap, and the one-state swap are witnessed. `Second/Cost.lean` and `Second/Rename.lean` are not recovered lemma by lemma, so those file-level clauses stay open.

## Close

The seed row is recovery=partial. On the one concrete step, terms plus assertions minus the size of what is given equals 1 and the class count does not fall.
