---
id: "DER-338"
code: "WDP-BINARY-HIDDEN-CHORD-REPAIR-OBSERVATION"
status: "DERIVED"
parents:
  - DER-342
  - OWE-01
  - OWE-03
lean_module: "WitnessedDifference.HiddenChordSquare"
lean_theorems:
  - "equal_finite_cost_iff"
  - "no_common_edit"
  - "observation_resolves_iff"
  - "one_bit_observations"
rust_oracle: "code/rust/checks/checks_g08/src/chord_square.rs"
test_tiers:
  unit: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  integration: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  e2e: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  mutation: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-338: Equal repair cost and observation sufficiency on the hidden chord-square

- **Statement** On the hidden chord-square, the two hidden chord completions (`h = 0, 1`) have the same finite minimum edit cost iff the visible side parities differ (`a ≠ b`) and both sides have an editable outer edge, with common minimum cost `1` (`equal_finite_cost_iff`). Successful edit sets for the two completions are always disjoint (`no_common_edit`), so when both completions are feasible, a deterministic minimum-edit decoder exists iff the supplied report separates them (`observation_resolves_iff`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `S2_symmetric_closure` (`OWE-01`, `OWE-03`), extending `DER-342`. Fixed topology, four visible outer labels, edit-permission mask, unit edge-flip cost, and both completions feasible for `observation_resolves_iff`.

- **Discharges / Extends** Specializes `DER-342` to hidden-chord repair ambiguity and characterizes exact one-report minimum-edit decidability (`one_bit_observations`), feeding priced decision trees in `DER-339`.

- **Counterexamples / Excluded Scope** Constant reports, the visible outer loop parity (`outer_parity_same`), and the common minimum repair cost `1` all assign identical outputs to both completions across all 144 equal-cost feasible pairs, leaving minimum-edit selection unresolved. Mixed-feasibility pairs (`104` single-feasible, `16` both-infeasible out of `512`) fall outside the both-feasible decoder criterion.

- **Lean / Rust / Receipt Pointers** [HiddenChordSquare Lean](../../../fm/lean/Math/WitnessedDifference/HiddenChordSquare.lean) · [Lean receipt](evidence/lean_receipts/HiddenChordSquare.verification.json) · [Chord-square Rust](../../../code/rust/checks/checks_g08/chord_square.rs) · [Editable chord-square Rust tests](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) · [Primitive check CLI](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs)

countermodel: When visible side parities differ (`a != b`) and both sides have an editable outer edge, completions `h = 0` and `h = 1` have defects `(1, 0)` and `(0, 1)`, identical outer parity, and identical minimum edit cost `1`, yet disjoint valid edit sets (`no_common_edit`).

obstructs: Outer-loop parity and optimal scalar repair cost (`1`) cannot determine a valid single-edge repair without a report distinguishing the hidden chord or full face parity.

## §1. Mathematical Statement

The historical `atlas/atlas_claim_ledger.md#der-338` account states the result for DER-338 in the [DAG JSON](../../derivation_dag.json). The direct source is the DER-342 editable-edge module
and its source-bound receipt. DER-342 specializes DER-133 from Omega Codex
revision `9297a5b31b0753e3445125f261b3ecadcf39946c`, with legacy provenance at
19L57G1 revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`.

The two hidden completions have the same finite minimum exactly when the
visible side parities differ and both sides have an editable outer edge.
The common minimum is one. Successful edit sets are disjoint. If both
completions are feasible, a supplied report admits a minimum-edit decoder
exactly when it separates the completions.

## §2. Formal Proof Correspondence

1. Fix the four visible labels and permission mask. With visible side parities
   `a,b` and chord bit `h`, the full face parities are `(a XOR h,b XOR h)`.
   `completion_defect` gives this identity. `outer_parity_same` follows by
   cancellation of the two chord contributions.
2. If `a=b`, the completions have face defects `(0,0)` and `(1,1)` in some order.
   The first costs zero and the second costs one, two, or is infeasible. If
   `a≠b`, the defects are `(1,0)` and `(0,1)` in some order. Each costs one if
   its own face has an editable outer edge. If a side is unavailable, its
   completion can cost two only when the opposite side and chord are editable.
   The other completion then costs one. Thus `equal_finite_cost_iff` holds.
3. By DER-342 `repair_iff`, a single edit repairs an assignment only when its
   defect equals the assignment’s defect. The two completions have distinct
   defects, giving `no_common_edit` for any edit cost.
4. For a fixed pair of feasible completions, `observation_resolves_iff` states
   that a deterministic minimum-edit policy exists exactly when the supplied
   report has distinct values for chord zero and chord one. The proof uses
   `no_common_edit` for necessity and DER-342 attainment for sufficiency. The
   readout has decidable equality. `one_bit_observations` checks that the chord
   and either full face parity separate the pair. A constant, the outer parity,
   or the common minimum cost leaves the relevant pair unresolved.

This task fixes the graph, outer labels, permissions, and unit flip costs. It
allows one report followed by one fixed edit. The observation claim applies to
two feasible completions. Mixed-feasibility pairs are counted in the census.

The [Lean module](../../../fm/lean/Math/WitnessedDifference/HiddenChordSquare.lean)
and [receipt](evidence/lean_receipts/HiddenChordSquare.verification.json)
contain seven public theorems. `observation_resolves_iff` uses `propext` and
`Quot.sound`. `equal_finite_cost_iff`, `no_common_edit`, and `isMinimumEdit_spec`
use `propext`. `completion_defect`, `outer_parity_same`, and `one_bit_observations`
are axiom-free.

## §3. Computational Complexity / Mechanics

The Rust test target contains the direct search and uses the shared
[chord-square module](../../../code/rust/checks/checks_g08/chord_square.rs)
for the fixed graph and parity calculations.

The [Rust test target](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) runs the direct search and checks the census (historical Lean census path: `lean4/HiddenChordSquareCensus.lean`) against it.

For each of the 16 visible assignments and 32 masks, the Rust oracle evaluates
both chord completions by enumerating eight normalized vertex labelings. It
forms each candidate edit by taking the edgewise difference from the input,
filters against the mask, and retains all minimum edits. The complete repair
sets from that oracle and the parity calculation agree on every completion.
The live Lean comparison checks each full minimum-edit set against the oracle.
All 512 pairs have disjoint repair sets. The feasibility counts are 392 both,
104 exactly one, and 16 neither. The equal finite count is 144, all at cost one.
On the 392 feasible pairs, the chord and each full face report resolve all 392.
The constant and outer parity reports resolve zero.

```text
lake build +WitnessedDifference.HiddenChordSquare
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.HiddenChordSquare --verify-receipt
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_editable_chord_square --test test_check_chord_square_repair_census -- --include-ignored --nocapture
```

## §4. Falsification Criteria / Negative Controls

Constant reports and outer parity provide controls that leave every feasible
pair unresolved. The equal-cost fixture also tests that a reported minimum
cost of one can leave the choice of edit unresolved.
