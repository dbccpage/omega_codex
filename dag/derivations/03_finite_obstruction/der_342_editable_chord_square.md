---
id: "DER-342"
code: "WDP-BINARY-EDITABLE-CHORD-SQUARE"
status: "DERIVED"
parents:
  - DER-133
  - OWE-01
  - OWE-03
lean_module: "WitnessedDifference.EditableChordSquare"
lean_theorems:
  - "assembles_iff_vertex_labels"
  - "minimumCost_spec"
  - "local_false_green_iff"
  - "repair_requires_breaking_flat_face"
rust_oracle: "code/rust/checks/checks_g08/src/chord_square.rs"
test_tiers:
  unit: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  integration: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  e2e: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
  mutation: "code/rust/checks/checks_g08/tests/test_editable_chord_square.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-342: Exact repair on the binary chord-square with locked edges

- **Statement** On the binary chord-square with locked-edge mask and unit flip cost, an assignment admits vertex labeling iff both face parities vanish (`assembles_iff_vertex_labels`), minimum edit cost equals `0` at zero defect, `1` when an editable edge type matches nonzero defect, `2` when unavailable directly but realizable via the remaining two edge types, and infeasible otherwise (`minimumCost_spec`). Local independent face repair succeeds while global repair fails iff only the chord is editable and face parities differ (`local_false_green_iff`), and feasible global minimum repair can require flipping an initially flat face (`repair_requires_breaking_flat_face`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `S2_symmetric_closure` (`OWE-01`, `OWE-03`), extending `DER-133`. Task: repair edge labels to match a vertex labeling; comparison class: all permitted subsets of the five edges under the declared permission mask; cost measure: count of flipped edges (`0`, `1`, `2`, or infeasible across all `1,024` mask/label configurations).

- **Discharges / Extends** Specializes `DER-133` to locked-edge binary repairs (`256` zero, `512` one, `120` two, `136` infeasible across `1,024` cases), pins the `16` local-green/global-red cases, and supplies exact repair costs to `DER-338`.

- **Counterexamples / Excluded Scope** When only the chord is editable and face parities are `(1, 0)`, each face appears individually repairable (flip chord vs keep flat) while no global vertex-labeling repair exists (`local_false_green_iff`, `16` cases); in other feasible configurations, greedy local non-disruption fails (`repair_requires_breaking_flat_face`).

- **Lean / Rust / Receipt Pointers** [EditableChordSquare Lean](../../../fm/lean/Math/WitnessedDifference/EditableChordSquare.lean) · [Lean receipt](evidence/lean_receipts/EditableChordSquare.verification.json) · [Chord-square Rust](../../../code/rust/checks/checks_g08/chord_square.rs) · [Editable chord-square Rust tests](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) · [Primitive check CLI](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs)

countermodel: With only the chord editable and face parities `(1, 0)`, face 0 is cleared by flipping the chord and face 1 is already flat, yet no shared subset edit yields a global vertex labeling (`local_false_green_iff`); separately, breaking an initially flat second face is forced by `repair_requires_breaking_flat_face`.

obstructs: Face-by-face existential repair (`local_false_green_iff`) cannot certify global chord-square consistency, and greedy preservation of flat faces misses global minimum-cost edits.

## §1. Mathematical Statement

The historical `atlas/atlas_claim_ledger.md#der-342` account states the result for DER-342 in the [DAG JSON](../../derivation_dag.json). The fixed topology and section theorem
are from DER-133 at Omega Codex revision `9297a5b31b0753e3445125f261b3ecadcf39946c`.
That source traces the chord-square to 19L57G1 revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`. This specialization supplies a binary
label and edit permission for each edge, with one unit of cost per edge flipped.

The comparison class is all subsets of editable edges. A repair must
produce edge labels that fit a vertex labeling. The minimum is zero at zero
defect, one when an editable type contributes the nonzero defect, and two
when that type is unavailable but both other types are available. The
remaining cases are infeasible. Separate face repair with global failure
occurs exactly when only the chord is editable and the face parities differ.

## §2. Formal Proof Correspondence

1. Apply the two-face criterion of DER-133 to the XOR group. This gives
   `assembles_iff`. The equivalent direct vertex-label criterion is
   `assembles_iff_vertex_labels`.
2. Face parities add under XOR edits. Thus a permitted edit repairs the
   assignment exactly when its face parity pair equals the input’s pair.
   This is `repair_iff`.
3. Reduce each edit to three bits by taking the XOR of each pair of outer
   edges and retaining the chord bit. This preserves the edit’s effect,
   preserves permission at the level of the three types, and weakly lowers
   its cost. Conversely, each permitted triple is realized at its exact cost
   by using one permitted edge for each set bit. Over three types the minimum
   follows by checking zero, a single type, and a pair of distinct types.
   `minimumCost_spec` gives an attained lower bound or excludes every edit.
4. The local predicate gives each face its own existentially quantified edit.
   `local_false_green_iff` characterizes global failure under that predicate.
   `repair_requires_breaking_flat_face` supplies a separate feasible case
   where both authorized single flips violate the initially flat second face.

The [Lean module](../../../fm/lean/Math/WitnessedDifference/EditableChordSquare.lean)
has nine public theorems. The [verification receipt](evidence/lean_receipts/EditableChordSquare.verification.json)
records their individual axiom dependencies and source and import hashes.
`assembles_iff_vertex_labels`, `minimumCost_spec`, and `local_false_green_iff`
use `propext` and `Quot.sound`. The other six public theorems use `propext`.

## §3. Computational Complexity / Mechanics

The Rust test target contains the direct search and uses the shared
[chord-square module](../../../code/rust/checks/checks_g08/chord_square.rs)
for the fixed graph and parity calculations.

The [Rust test target](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) implements the minimum-edit search and compares the census (historical Lean census path: `lean4/EditableChordSquareCensus.lean`) with the direct baseline.

```text
lake build +WitnessedDifference.EditableChordSquare
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.EditableChordSquare --verify-receipt
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_editable_chord_square --test test_check_chord_square_repair_census -- --include-ignored --nocapture
```

The direct search fixes the vertex-0 label at zero, tests the remaining eight
labelings, and minimizes the number of differing edges among those labelings
that match all locked edges. A second search propagates the locked constraints
first and scores the remaining component-label choices. The searches and both
parity classifiers agree in all 1,024 cases, with minimum-cost counts
`[256, 512, 120, 136]` for zero, one, two, and infeasible. Direct local checks
confirm 16 separately repairable but globally infeasible cases. Propagation
scores 1,944 labelings after consistency checks. The reported work counts use
different operation units and establish no execution-time comparison.

## §4. Falsification Criteria / Negative Controls

The separately repairable but globally infeasible cases test the distinction
between independent face edits and one shared edit. The two-flip fixture
checks that a minimum repair can require breaking the initially flat face.
